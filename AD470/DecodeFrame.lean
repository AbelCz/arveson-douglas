import AD470.FlattenedSystem
import AD470.LocalKernel

/-! Reassemble transverse polynomial columns in the original chart variables. -/

noncomputable section
namespace AD470.DecodeFrame
open scoped BigOperators Matrix
open FlattenedSystem ChartSubstitution

variable {k j m b s u L : ℕ}

/-- Decode the row ordering of the flattened system, with the first variable longitudinal. -/
def decodeColumn (q : Fin (s*j) → Poly k) (c : Fin s) : Poly (k+1) :=
  ∑ t : Fin j, MvPolynomial.X 0 ^ (t : ℕ) *
    MvPolynomial.rename Fin.succ (q (finProdFinEquiv (c,t)))

def decodeMatrix (B : Matrix (Fin (s*j)) (Fin u) (Poly k)) :
    Matrix (Fin s) (Fin u) (Poly (k+1)) :=
  fun c a => decodeColumn (fun i => B i a) c

theorem finSucc_rename (p : Poly k) :
    MvPolynomial.finSuccEquiv ℂ k (MvPolynomial.rename Fin.succ p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C z => simp [MvPolynomial.rename_C, MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.rename_X, MvPolynomial.finSuccEquiv_X_succ, hp]

theorem longitudinal_decode (q : Fin (s*j) → Poly k) (c : Fin s) :
    MvPolynomial.finSuccEquiv ℂ k (decodeColumn q c) =
      Problem470.Transverse.decode (fun ct => q (finProdFinEquiv ct)) c := by
  simp only [decodeColumn, map_sum, map_mul, map_pow, MvPolynomial.finSuccEquiv_X_zero,
    finSucc_rename, Problem470.Transverse.decode]

theorem decodeColumn_kernel (A : Matrix (Fin b) (Fin s) (Poly (k+1)))
    (hA : ∀ r c, (A r c).totalDegree ≤ m) (q : Fin (s*j) → Poly k)
    (hq : (block j m A).mulVec q = 0) : A.mulVec (decodeColumn q) = 0 := by
  let Q (ct : Fin s × Fin j) := q (finProdFinEquiv ct)
  have hflat : (Problem470.Transverse.flatten (longitudinal A) j m).mulVec Q = 0 := by
    funext rt
    let F (i : Fin (s*j)) := block j m A (finProdFinEquiv rt) i * q i
    calc
      _ = ∑ ct : Fin s × Fin j, F (finProdFinEquiv ct) := by
        apply Finset.sum_congr rfl
        intro ct _
        change _ * _ = Problem470.Transverse.flatten (longitudinal A) j m
          (finProdFinEquiv.symm (finProdFinEquiv rt)) (finProdFinEquiv.symm (finProdFinEquiv ct)) * _
        simp only [Equiv.symm_apply_apply]
        rfl
      _ = ∑ i, F i := finProdFinEquiv.sum_comp F
      _ = 0 := congrFun hq (finProdFinEquiv rt)
  have hdeg (r : Fin b) (c : Fin s) (n : ℕ) (hn : m < n) :
      (longitudinal A r c).coeff n = 0 := by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    change (MvPolynomial.finSuccEquiv ℂ k (A r c)).natDegree < n
    rw [MvPolynomial.natDegree_finSuccEquiv]
    exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans_lt ((hA r c).trans_lt hn)
  have hlong := (Problem470.Transverse.exact_flattening (longitudinal A) hdeg Q).mpr hflat
  funext r
  apply (MvPolynomial.finSuccEquiv ℂ k).injective
  simpa only [Matrix.mulVec, dotProduct, map_sum, map_mul, longitudinal_decode, Pi.zero_apply,
    map_zero, longitudinal, Q] using congrFun hlong r

theorem decodeMatrix_kernel (A : Matrix (Fin b) (Fin s) (Poly (k+1)))
    (hA : ∀ r c, (A r c).totalDegree ≤ m) (B : Matrix (Fin (s*j)) (Fin u) (Poly k))
    (hB : block j m A * B = 0) : A * decodeMatrix B = 0 := by
  funext r a
  have hcol : (block j m A).mulVec (fun i => B i a) = 0 := by
    funext i
    exact congrFun (congrFun hB i) a
  exact congrFun (decodeColumn_kernel A hA _ hcol) r

theorem decodeColumn_degree (q : Fin (s*j) → Poly k) (hq : ∀ i, (q i).totalDegree ≤ L)
    (c : Fin s) : (decodeColumn q c).totalDegree ≤ j+L := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro t _
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_X_pow]
  exact Nat.add_le_add t.isLt.le ((MvPolynomial.totalDegree_rename_le _ _).trans (hq _))

theorem decodeMatrix_degree (B : Matrix (Fin (s*j)) (Fin u) (Poly k))
    (hB : ∀ i a, (B i a).totalDegree ≤ L) (c : Fin s) (a : Fin u) :
    (decodeMatrix B c a).totalDegree ≤ j+L :=
  decodeColumn_degree _ (fun i => hB i a) c

private theorem norm_term (n : ℕ) (p : Poly k) :
    coeffNorm (fun _ => 1) ((MvPolynomial.X 0 : Poly (k+1))^n * MvPolynomial.rename Fin.succ p) ≤
      coeffNorm (fun _ => 1) p := by
  have hx : coeffNorm (fun _ => 1) ((MvPolynomial.X 0 : Poly (k+1)) ^ n) ≤ 1 := by
    simpa only [coeffNorm_X, one_pow] using
      coeffNorm_pow_le (r := fun _ => 1) (fun _ => zero_le_one) (MvPolynomial.X (0 : Fin (k+1))) n
  have hp : coeffNorm (fun _ => 1) (MvPolynomial.rename Fin.succ p) ≤ coeffNorm (fun _ => 1) p :=
    coeffNorm_substitute_le (fun _ => zero_le_one) (fun _ => 1) (MvPolynomial.X ∘ Fin.succ)
      (fun i => (coeffNorm_X (fun _ => 1) i.succ).le) p
  exact (coeffNorm_mul_le (fun _ => zero_le_one) _ _).trans
    ((mul_le_of_le_one_left (coeffNorm_nonneg (fun _ => zero_le_one) _) hx).trans hp)

theorem decodeColumn_size (q : Fin (s*j) → Poly k) :
    LocalKernel.polynomialColumnSize (decodeColumn q) ≤ LocalKernel.polynomialColumnSize q := by
  unfold LocalKernel.polynomialColumnSize
  calc
    _ ≤ ∑ c : Fin s, ∑ t : Fin j, coeffNorm (fun _ => 1) (q (finProdFinEquiv (c,t))) :=
      Finset.sum_le_sum fun c _ => (coeffNorm_sum_le (fun _ => zero_le_one) _ _).trans
        (Finset.sum_le_sum fun t _ => norm_term _ _)
    _ = ∑ ct : Fin s × Fin j, coeffNorm (fun _ => 1) (q (finProdFinEquiv ct)) := by
      rw [Fintype.sum_prod_type]
    _ = _ := finProdFinEquiv.sum_comp (fun i => coeffNorm (fun _ => 1) (q i))

theorem decodeMatrix_columnSize (B : Matrix (Fin (s*j)) (Fin u) (Poly k)) (a : Fin u) :
    LocalKernel.polynomialColumnSize (fun c => decodeMatrix B c a) ≤
      LocalKernel.polynomialColumnSize (fun i => B i a) :=
  decodeColumn_size _

end AD470.DecodeFrame
