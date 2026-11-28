import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import AD470.Prior.PolynomialFrameCutoff

/-! Polynomial kernel columns obtained from a square pivot submatrix. -/

noncomputable section
open Matrix
open scoped BigOperators Matrix

namespace AD470.AdjugateFrame

variable {R : Type*} [CommRing R] {q h : Type*} [Fintype q] [DecidableEq q]
  [Fintype h] [DecidableEq h]

/-- One column for each free coordinate, with the pivot denominator cleared. -/
def frame (B : Matrix q q R) (C : Matrix q h R) : Matrix (q ⊕ h) h R :=
  fromRows (-(B.adjugate * C)) (B.det • (1 : Matrix h h R))

theorem pivot_kernel (B : Matrix q q R) (C : Matrix q h R) :
    fromCols B C * frame B C = 0 := by
  rw [frame, fromCols_mul_fromRows, Matrix.mul_neg, ← Matrix.mul_assoc, mul_adjugate,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, neg_add_cancel]

theorem columns_independent [IsDomain R] (B : Matrix q q R) (C : Matrix q h R)
    (hB : B.det ≠ 0) : LinearIndependent R (frame B C).col := by
  rw [← Matrix.mulVec_injective_iff]
  intro v w hvw
  funext j
  have hj := congrFun hvw (Sum.inr j)
  simpa [frame, fromRows_mulVec, smul_mulVec_assoc, hB] using hj

/-- The cleared columns are also independent after embedding into a field. -/
theorem columns_independent_over_field {K : Type*} [Field K] (f : R →+* K)
    (B : Matrix q q R) (C : Matrix q h R) (hB : f B.det ≠ 0) :
    LinearIndependent K ((frame B C).map f).col := by
  classical
  rw [← Matrix.mulVec_injective_iff]
  intro v w hvw
  funext i
  have bottom (u : h → K) : (((frame B C).map f) *ᵥ u) (Sum.inr i) = f B.det * u i := by
    change (∑ j, f (B.det * (1 : Matrix h h R) i j) * u j) = _
    simp [Matrix.one_apply, apply_ite f, mul_ite, ite_mul]
  exact mul_left_cancel₀ hB (by simpa only [bottom] using congrFun hvw (Sum.inr i))

/-- Kernel membership of a row span transfers along an injective ring map,
as when the scalars are extended to the rational function field. -/
theorem kernel_of_row_span {K b : Type*} [Field K]
    (f : R →+* K) (hf : Function.Injective f) (B : Matrix q q R)
    (C : Matrix q h R) (A : Matrix b (q ⊕ h) R)
    (hrows : ∀ i, (A.map f).row i ∈
      Submodule.span K (Set.range ((fromCols B C).map f).row)) :
    A * frame B C = 0 := by
  let P := (frame B C).map f
  have hPivot : (fromCols B C).map f * P = 0 := by
    rw [← Matrix.map_mul, pivot_kernel]
    ext i j
    exact map_zero f
  have hspan : Submodule.span K (Set.range ((fromCols B C).map f).row) ≤
      LinearMap.ker P.vecMulLinear := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact congrFun hPivot i
  ext i j
  apply hf
  have hi := congrFun (show P.vecMulLinear ((A.map f).row i) = 0 from hspan (hrows i)) j
  have mapped := congrArg (fun M : Matrix b h K => M i j)
    (show (A * frame B C).map f = A.map f * P from Matrix.map_mul)
  exact mapped.trans (hi.trans (map_zero f).symm)

section Degree
variable {σ S : Type*} [CommRing S]

/-- The Leibniz formula bounds the total degree of every determinant. -/
theorem det_totalDegree_le (B : Matrix q q (MvPolynomial σ S)) (m : ℕ)
    (hB : ∀ i j, (B i j).totalDegree ≤ m) :
    B.det.totalDegree ≤ Fintype.card q * m := by
  classical
  rw [Matrix.det_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro π _
  have hp : (∏ i, B (π i) i).totalDegree ≤ Fintype.card q * m := by
    refine (MvPolynomial.totalDegree_finset_prod _ _).trans ?_
    exact (Finset.sum_le_sum fun i _ => hB (π i) i).trans_eq (by simp)
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;>
    simpa [hs, Units.smul_def] using hp

omit [Fintype h] in
/-- Each pivot entry is a Cramer determinant with one column replaced. -/
theorem frame_totalDegree_le (B : Matrix q q (MvPolynomial σ S))
    (C : Matrix q h (MvPolynomial σ S)) (m : ℕ)
    (hB : ∀ i j, (B i j).totalDegree ≤ m) (hC : ∀ i j, (C i j).totalDegree ≤ m)
    (i : q ⊕ h) (j : h) : ((frame B C) i j).totalDegree ≤ Fintype.card q * m := by
  classical
  cases i with
  | inl t =>
    change (-((B.adjugate * C) t j)).totalDegree ≤ _
    rw [MvPolynomial.totalDegree_neg]
    change ((B.adjugate *ᵥ (fun k => C k j)) t).totalDegree ≤ _
    rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
    apply det_totalDegree_le
    intro a b
    by_cases hab : b = t
    · subst b
      simpa using hC a j
    · simpa [Matrix.updateCol_ne hab] using hB a b
  | inr t =>
    change (B.det * (1 : Matrix h h _) t j).totalDegree ≤ _
    by_cases ht : t = j
    · simpa [Matrix.one_apply, ht] using det_totalDegree_le B m hB
    · simp [Matrix.one_apply, ht]

end Degree

section Rank
variable {K V ι b s : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem select_basis [Finite ι] (v : ι → V) (n : ℕ)
    (hn : n = Module.finrank K (Submodule.span K (Set.range v))) :
    ∃ e : Fin n ↪ ι, LinearIndependent K (v ∘ e) ∧
      Submodule.span K (Set.range (v ∘ e)) = Submodule.span K (Set.range v) := by
  classical
  obtain ⟨κ, a, ha, hspan, hlin⟩ := exists_linearIndependent' K v
  letI : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite _
  have hc : Fintype.card κ = n := by
    rw [hn, ← hspan]
    exact linearIndependent_iff_card_eq_finrank_span.mp hlin
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨e.toEmbedding.trans ⟨a,ha⟩, hlin.comp e e.injective, ?_⟩
  change Submodule.span K (Set.range ((v ∘ a) ∘ e)) = _
  rw [e.surjective.range_comp, hspan]

/-- A maximal square minor can be chosen with rows spanning the full row space. -/
theorem exists_rank_pivot [Fintype b] [Fintype s] (A : Matrix b s K) :
    ∃ (r : Fin A.rank ↪ b) (c : Fin A.rank ↪ s),
      (A.submatrix r c).det ≠ 0 ∧
      Submodule.span K (Set.range (A.row ∘ r)) = Submodule.span K (Set.range A.row) := by
  classical
  obtain ⟨r, hri, hrs⟩ := select_basis A.row A.rank A.rank_eq_finrank_span_row
  let M := A.submatrix r id
  have hrM : LinearIndependent K M.row := hri
  have hrank : A.rank = M.rank := by simpa using hrM.rank_matrix.symm
  obtain ⟨c, hci, _⟩ := select_basis M.col A.rank (hrank.trans M.rank_eq_finrank_span_cols)
  have hu : IsUnit (A.submatrix r c) := Matrix.linearIndependent_cols_iff_isUnit.mp hci
  exact ⟨r, c, ((A.submatrix r c).isUnit_iff_isUnit_det.mp hu).ne_zero, hrs⟩

/-- Over an integral domain the maximal minor selected after scalar extension
has a nonzero determinant in the original ring. -/
theorem exists_domain_pivot [Fintype b] [Fintype s] (f : R →+* K) (A : Matrix b s R) :
    ∃ (r : Fin (A.map f).rank ↪ b) (c : Fin (A.map f).rank ↪ s),
      (A.submatrix r c).det ≠ 0 ∧
      Submodule.span K (Set.range ((A.map f).row ∘ r)) =
        Submodule.span K (Set.range (A.map f).row) := by
  obtain ⟨r, c, hdet, hrs⟩ := exists_rank_pivot (A.map f)
  refine ⟨r, c, ?_, hrs⟩
  intro hz
  apply hdet
  change (f.mapMatrix (A.submatrix r c)).det = 0
  rw [← RingHom.map_det, hz, map_zero]

/-- Reorder the coordinates by a pivot split and lift annihilation of the
pivot rows back to the entire matrix. -/
theorem full_row_kernel (f : R →+* K) (hf : Function.Injective f)
    (A : Matrix b s R) (r : q → b) (e : q ⊕ h ≃ s)
    (hrs : Submodule.span K (Set.range ((A.map f).row ∘ r)) =
      Submodule.span K (Set.range (A.map f).row)) :
    A.submatrix id e * frame (A.submatrix r (e ∘ Sum.inl)) (A.submatrix r (e ∘ Sum.inr)) = 0 := by
  apply kernel_of_row_span f hf
  intro i
  let L := LinearMap.funLeft K K e
  have hm : (A.map f).row i ∈ Submodule.span K (Set.range ((A.map f).row ∘ r)) := by
    rw [hrs]
    exact Submodule.subset_span ⟨i,rfl⟩
  apply Submodule.span_induction (p := fun x _ =>
      L x ∈ Submodule.span K (Set.range
        ((fromCols (A.submatrix r (e ∘ Sum.inl)) (A.submatrix r (e ∘ Sum.inr))).map f).row))
    _ _ _ _ hm
  · rintro _ ⟨t,rfl⟩
    apply Submodule.subset_span
    refine ⟨t, ?_⟩
    funext j
    cases j <;> rfl
  · simp
  · intro x y _ _ hx hy
    simpa using Submodule.add_mem _ hx hy
  · intro a x _ hx
    simpa using Submodule.smul_mem _ a hx

/-- All polynomial matrices admit the adjugate frame on reordering their
columns. The complementary coordinate type has exactly the nullity. -/
theorem exists_polynomial_frame {σ S : Type*} [CommRing S] [IsDomain S]
    [Fintype b] [Fintype s] (f : MvPolynomial σ S →+* K) (hf : Function.Injective f)
    (A : Matrix b s (MvPolynomial σ S)) (m : ℕ) (hA : ∀ i j, (A i j).totalDegree ≤ m) :
    ∃ (u : ℕ) (e : Fin (A.map f).rank ⊕ Fin u ≃ s)
      (P : Matrix (Fin (A.map f).rank ⊕ Fin u) (Fin u) (MvPolynomial σ S)),
      (A.map f).rank + u = Fintype.card s ∧ (A.submatrix id e) * P = 0 ∧
      LinearIndependent (MvPolynomial σ S) P.col ∧
      (∀ i j, (P i j).totalDegree ≤ (A.map f).rank * m) := by
  classical
  obtain ⟨r, c, hd, hrs⟩ := exists_domain_pivot f A
  let T := {x : s // x ∉ Set.range c}
  let e : Fin (A.map f).rank ⊕ Fin (Fintype.card T) ≃ s :=
    ((Equiv.ofInjective c c.injective).sumCongr (Fintype.equivFin T).symm).trans
      (Equiv.sumCompl (· ∈ Set.range c))
  let B := A.submatrix r (e ∘ Sum.inl)
  let C := A.submatrix r (e ∘ Sum.inr)
  refine ⟨Fintype.card T, e, frame B C, ?_, full_row_kernel f hf A r e hrs,
    columns_independent B C hd, ?_⟩
  · simpa using Fintype.card_congr e
  · intro i j
    simpa using frame_totalDegree_le B C m (fun i j => hA _ _) (fun i j => hA _ _) i j

/-- Return the frame to the original coordinates, retaining independence. -/
theorem exists_frame_original {σ S : Type*} [CommRing S] [IsDomain S] [Fintype b] [Fintype s]
    (f : MvPolynomial σ S →+* K) (hf : Function.Injective f)
    (A : Matrix b s (MvPolynomial σ S)) (m : ℕ) (hA : ∀ i j, (A i j).totalDegree ≤ m) :
    ∃ (u : ℕ) (P : Matrix s (Fin u) (MvPolynomial σ S)),
      (A.map f).rank + u = Fintype.card s ∧ A * P = 0 ∧
      LinearIndependent (MvPolynomial σ S) P.col ∧
      (∀ i j, (P i j).totalDegree ≤ (A.map f).rank * m) := by
  obtain ⟨u,e,P,hu,hker,hi,hdeg⟩ := exists_polynomial_frame f hf A m hA
  let P' := P.submatrix e.symm id
  have hback : P'.submatrix e id = P := by ext i j; simp [P']
  refine ⟨u,P',hu,?_,?_,fun i j => hdeg _ _⟩
  · have hm := Matrix.submatrix_mul_equiv A P' id e id
    rwa [hback, hker, submatrix_id_id, eq_comm] at hm
  · rw [← Matrix.mulVec_injective_iff] at hi ⊢
    intro x y hxy
    apply hi
    funext i
    simpa [P', Matrix.mulVec, dotProduct] using congrFun hxy (e i)
end Rank

section Dimension
variable {σ S b s t : Type*} [Field S] [Fintype σ] [Fintype s] [Fintype t]

/-- Completing a bounded occupation vector by its unused degree. -/
def addSlack (σ : Type*) [Fintype σ] (n : ℕ) :
    {v : σ → ℕ // ∑ i, v i ≤ n} ≃ {v : Option σ → ℕ // ∑ i, v i = n} where
  toFun v := ⟨fun i => i.elim (n - ∑ x, v.1 x) v.1, by
    rw [Fintype.sum_option]
    exact Nat.sub_add_cancel v.2⟩
  invFun v := ⟨fun t => v.1 (some t), by
    have hv := v.2
    rw [Fintype.sum_option] at hv
    change (∑ t, v.1 (some t)) ≤ n
    omega⟩
  left_inv _ := rfl
  right_inv v := by
    ext i
    cases i with
    | none =>
      change n - (∑ t, v.1 (some t)) = v.1 none
      have hv := v.2
      rw [Fintype.sum_option] at hv
      omega
    | some t => rfl

/-- Stars and bars for the scalar space with a total degree cutoff. -/
theorem finrank_truncated (n : ℕ) :
    Module.finrank S (MvPolynomial.restrictTotalDegree σ S n) =
      (Fintype.card σ + n).choose (Fintype.card σ) := by
  classical
  let X := {d : σ →₀ ℕ // d.sum (fun _ a => a) ≤ n}
  let e : X ≃ Sym (Option σ) n :=
    (Finsupp.equivFunOnFinite.subtypeEquiv (by
      intro v
      simp [Finsupp.sum_fintype])).trans
      ((addSlack σ n).trans (Sym.equivNatSumOfFintype (Option σ) n).symm)
  letI : Fintype X := Fintype.ofEquiv _ e.symm
  let B : Basis X S (MvPolynomial.restrictTotalDegree σ S n) := MvPolynomial.basisRestrictSupport S _
  calc
    _ = Fintype.card X := Module.finrank_eq_card_basis B
    _ = Fintype.card (Sym (Option σ) n) := Fintype.card_congr e
    _ = _ := by rw [Sym.card_sym_eq_choose, Fintype.card_option,
      show Fintype.card σ + 1 + n - 1 = Fintype.card σ + n by omega, Nat.choose_symm_add]

private def forgetDegree (n : ℕ) :
    (s → MvPolynomial.restrictTotalDegree σ S n) →ₗ[S] s → MvPolynomial σ S :=
  LinearMap.pi fun i => (MvPolynomial.restrictTotalDegree σ S n).subtype.comp (LinearMap.proj i)

/-- All vector polynomials of degree at most n killed by A. -/
def boundedKernel (A : Matrix b s (MvPolynomial σ S)) (n : ℕ) :
    Submodule S (s → MvPolynomial.restrictTotalDegree σ S n) :=
  LinearMap.ker ((A.mulVecLin.restrictScalars S).comp (forgetDegree n))

/-- Independent polynomial kernel columns permit all scalar multiples whose
degrees fit the cutoff. The resulting dimension count is over the base field. -/
theorem kernel_dimension (A : Matrix b s (MvPolynomial σ S)) (P : Matrix s t (MvPolynomial σ S))
    (hp : A * P = 0) (hi : LinearIndependent (MvPolynomial σ S) P.col)
    (a l : ℕ) (hdeg : ∀ i j, (P i j).totalDegree ≤ a) :
    Fintype.card t * (Fintype.card σ + l).choose (Fintype.card σ) ≤
      Module.finrank S (boundedKernel A (a+l)) := by
  classical
  let L := (P.mulVecLin.restrictScalars S).comp (forgetDegree (s := t) l)
  have hLP (x : t → MvPolynomial.restrictTotalDegree σ S l) (i : s) :
      L x i ∈ MvPolynomial.restrictTotalDegree σ S (a+l) := by
    apply (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
    apply MvPolynomial.totalDegree_finsetSum_le
    intro j _
    exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hdeg i j)
      ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp (x j).property))
  let M := LinearMap.pi fun i => ((LinearMap.proj i).comp L).codRestrict
    (MvPolynomial.restrictTotalDegree σ S (a+l)) (fun x => hLP x i)
  have hMA (x : t → MvPolynomial.restrictTotalDegree σ S l) : M x ∈ boundedKernel A (a+l) := by
    change A *ᵥ (P *ᵥ (fun j => (x j).val)) = 0
    rw [mulVec_mulVec, hp, zero_mulVec]
  let N := M.codRestrict (boundedKernel A (a+l)) hMA
  have hn : Function.Injective N := by
    intro x y hxy
    have hmx : P *ᵥ (fun j => (x j).val) = P *ᵥ (fun j => (y j).val) := by
      funext i
      exact congrArg (fun z : boundedKernel A (a+l) => (z.val i).val) hxy
    have he := (Matrix.mulVec_injective_iff.mpr hi) hmx
    exact funext fun j => Subtype.ext (congrFun he j)
  simpa [Module.finrank_pi_fintype, finrank_truncated] using
    (LinearMap.finrank_le_finrank_of_injective hn)

/-- The exact dimension step in the sampling proof, at its specified cutoff.
The rank is computed over the rational function field. -/
theorem strict_kernel_dimension {S : Type*} [Field S] {k b s h m : ℕ}
    (A : Matrix (Fin b) (Fin s) (MvPolynomial (Fin (k+1)) S))
    (hA : ∀ i j, (A i j).totalDegree ≤ m)
    (hr : (A.map (algebraMap _ (FractionRing (MvPolynomial (Fin (k+1)) S)))).rank +
        (h+1) = s) :
    let j := (k+1) * s^2 * m
    h * (k+1+j).choose (k+1) < Module.finrank S (boundedKernel A j) := by
  classical
  let R := MvPolynomial (Fin (k+1)) S
  let f := algebraMap R (FractionRing R)
  let q := (A.map f).rank
  let j := (k+1) * s^2 * m
  change h * (k+1+j).choose (k+1) < Module.finrank S (boundedKernel A j)
  change q + (h+1) = s at hr
  obtain ⟨u,P,hu,hker,hi,hdeg⟩ :=
    exists_frame_original f (IsFractionRing.injective R (FractionRing R)) A m hA
  change q + u = Fintype.card (Fin s) at hu
  rw [Fintype.card_fin] at hu
  have he : u = h+1 := by omega
  have hsub : (h+1)*q ≤ s*s := Nat.mul_le_mul (by omega) (by omega)
  have hbudget : (h+1)*(q*m)*(k+1) ≤ j := by
    calc
      _ = (k+1) * ((h+1)*q) * m := by ring
      _ ≤ (k+1) * (s*s) * m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsub)
      _ = j := by simp [j, pow_two]
  have hamin : q*m ≤ j := (show q*m ≤ (h+1)*(q*m)*(k+1) by
    exact (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))).trans hbudget
  have hl := kernel_dimension A P hker hi (q*m) (j-q*m) hdeg
  rw [Fintype.card_fin, he, Fintype.card_fin, Nat.add_sub_of_le hamin] at hl
  exact (Problem470.full_rank_cutoff k h (q*m) j hamin hbudget).trans_le hl
end Dimension

#print axioms pivot_kernel
#print axioms columns_independent
#print axioms columns_independent_over_field
#print axioms kernel_of_row_span
#print axioms frame_totalDegree_le
#print axioms exists_domain_pivot
#print axioms exists_polynomial_frame
#print axioms kernel_dimension
#print axioms strict_kernel_dimension

end AD470.AdjugateFrame
