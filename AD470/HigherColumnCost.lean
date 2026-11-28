import AD470.AffineKernelColumn
import AD470.FrozenIsometry

/-! The exact Gaussian coefficient cost of a higher fixed-space column after
undoing the frozen fiber coordinates and the ball radius. -/

noncomputable section
open scoped BigOperators Matrix
namespace AD470.HigherColumnCost

open FixedComplex FrozenTransport FrozenIsometry AffineKernelColumn
open LocalKernel (Radius)
variable {k : ℕ}

def inverseMatrix (I : Ideal (Poly k)) (L : ℕ) (a : Fin k → ℂ) (n : ℕ) :
    Matrix (Fin (sequence I L n).source) (Fin (sequence I L n).source) ℂ :=
  LinearMap.toMatrix' (tupleChange I L a n).symm.toLinearMap

theorem inverseMatrix_apply (I : Ideal (Poly k)) (L : ℕ) (a : Fin k → ℂ) (n : ℕ)
    (x : Fin (sequence I L n).source → ℂ) :
    (inverseMatrix I L a n).mulVec x = (tupleChange I L a n).symm x := by
  rw [← Matrix.toLin'_apply,inverseMatrix,Matrix.toLin'_toMatrix']
  rfl

def coefficientSq {s : ℕ} (σ : Radius) (q : Fin s → Poly k) : ℝ :=
  ∑ i, ∑ α ∈ (q i).support, factorialWeight α * (σ.val⁻¹^(∑ j, α j))^2 * ‖(q i).coeff α‖^2

/-- Exact cost for every fixed next-space vector that represents the returned
column; the formula is independent of which coordinates are used to prove membership. -/
theorem column_exact (I : Ideal (Poly k)) (L n : ℕ) (a : Fin k → ℂ) (σ : Radius)
    (q : Fin (sequence I L n).source → Poly k) (u : Fin (sequence I L (n+1)).source → ℂ)
    (hu : combination (sequence I L (n+1)) u = column a σ (inverseMatrix I L a n) q) :
    movingSq I L a (n+1) u = coefficientSq σ q := by
  classical
  let G := JetEmbedding.frozen I L a n
  let v := (JetEmbedding.frozen I L a (n+1)).T u
  let W (α : Fin k →₀ ℕ) : ℂ := (σ.val : ℂ)⁻¹^(∑ j, α j)
  let X (α : Fin k →₀ ℕ) (i : Fin (sequence I L n).source) := (q i).coeff α
  let V := tupleChange I L a n
  have hv (α : Fin k →₀ ℕ) : v.coeff α = G.T (V.symm (W α • X α)) := by
    change (JetEmbedding.adjoin G.T a (combination (sequence I L (n+1)) u)).coeff α = _
    rw [JetEmbedding.adjoin_coeff,hu,V.symm.map_smul]
    apply congrArg G.T
    funext i
    change (JetTransport.translate a (column a σ (inverseMatrix I L a n) q i)).coeff α = _
    rw [frozen_coefficient, inverseMatrix_apply]
    rfl
  have hc (α : Fin k →₀ ℕ) : cost I L a n (v.coeff α) =
      (σ.val⁻¹^(∑ j, α j))^2 * ∑ i, ‖(q i).coeff α‖^2 := by
    rw [hv]
    change movingSq I L a n (V.symm (W α • X α)) = _
    rw [tupleChange_symm_sq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [W,X,norm_smul,norm_pow,norm_inv,Complex.norm_real,Real.norm_of_nonneg σ.property.1.le,mul_pow]
  let S := Finset.univ.biUnion (fun i => (q i).support)
  have hsu (i) : (q i).support ⊆ S := (Finset.subset_biUnion_of_mem (fun j => (q j).support) (Finset.mem_univ i))
  have hsv : v.support ⊆ S := by
    intro α hα
    by_contra hn
    have hx : X α = 0 := funext fun i => MvPolynomial.not_mem_support_iff.mp (fun hm => hn (hsu i hm))
    exact MvPolynomial.mem_support_iff.mp hα (by rw [hv,hx,smul_zero,V.symm.map_zero,G.T.map_zero])
  change (∑ α ∈ v.support, factorialWeight α * cost I L a n (v.coeff α)) = _
  calc
    _ = ∑ α ∈ S, factorialWeight α * cost I L a n (v.coeff α) := by
      apply Finset.sum_subset hsv
      intro α _ hα
      rw [MvPolynomial.not_mem_support_iff.mp hα,(cost_eq_zero_iff ..).mpr rfl,mul_zero]
    _ = ∑ i, ∑ α ∈ S, factorialWeight α * (σ.val⁻¹^(∑ j, α j))^2 * ‖(q i).coeff α‖^2 := by
      simp_rw [hc, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact (Finset.sum_subset (hsu i) (fun α _ hα => by simp [MvPolynomial.not_mem_support_iff.mp hα])).symm

theorem coefficientSq_bound {s D : ℕ} (σ : Radius) (q : Fin s → Poly k)
    (hd : ∀ i, (q i).totalDegree ≤ D) :
    coefficientSq σ q ≤ (σ.val⁻¹^D)^2 * (BallFrame.columnFactorial q)^2 := by
  classical
  have nonneg (p : Poly k) : 0 ≤ BallFrame.factorialSq p := by
    unfold BallFrame.factorialSq
    positivity
  rw [BallFrame.columnFactorial, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => nonneg (q i))),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [BallFrame.factorialSq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro α hα
  have hsum := (MvPolynomial.le_totalDegree hα).trans (hd i)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hsum
  have hinv := (one_le_inv₀ σ.property.1).mpr σ.property.2
  have hp := pow_le_pow_left₀ (pow_nonneg (inv_nonneg.mpr σ.property.1.le) _)
    (pow_le_pow_right₀ hinv hsum) 2
  change factorialWeight α * _ * _ ≤ _ * (factorialWeight α * _)
  rw [← mul_assoc, mul_comm ((σ.val⁻¹^D)^2) (factorialWeight α)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (factorialWeight_nonneg α)) (sq_nonneg _)

/-- A normalized kernel column has coordinates in the fixed next space with
the inverse-radius loss determined by that space's chosen degree cutoff. -/
theorem fixed_column (I : Ideal (Poly k)) (L n : ℕ) (a : Fin k → ℂ) (σ : Radius)
    (q : Fin (sequence I L n).source → Poly k)
    (hk : (rowInChart a σ (sequence I L n) (inverseMatrix I L a n)).mulVec q = 0)
    (hd : ∀ i, (q i).totalDegree ≤ nextDegree (sequence I L n)) :
    ∃ u : Fin (sequence I L (n+1)).source → ℂ,
      combination (sequence I L (n+1)) u = column a σ (inverseMatrix I L a n) q ∧
      movingSq I L a (n+1) u = coefficientSq σ q ∧
      movingSq I L a (n+1) u ≤ (σ.val⁻¹^nextDegree (sequence I L n))^2 * (BallFrame.columnFactorial q)^2 := by
  obtain ⟨u,hu⟩ := fixed_coordinates a σ (sequence I L n) (inverseMatrix I L a n) q hk hd
  have he := column_exact I L n a σ q u hu
  exact ⟨u,hu,he,he.le.trans (coefficientSq_bound σ q hd)⟩

end AD470.HigherColumnCost
