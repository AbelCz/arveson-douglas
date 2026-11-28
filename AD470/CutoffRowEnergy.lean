import AD470.GraphCore
import Mathlib.Algebra.Order.Chebyshev

/-! The squared moving Gaussian norm of a full cutoff commutator row. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace AD470.CutoffRowEnergy
open WeakDolbeault GraphCore FixedComplex
variable {k : ℕ} {I : Ideal (Poly k)} {L n : ℕ}

def row (m : ℕ) (f : Fin k → Space k → Coeff I L n) (x : Space k) : Coeff I L n :=
  ∑ j, dbarCoord j (cutoff m) x • f j x

/-- The same fiber norm occurs on both sides of the finite-sum estimate. -/
theorem size_sum_sq {s : ℕ} (x : Space k) (v : Fin s → Coeff I L n) :
    size I L n x (∑ j, v j)^2 ≤ (s:ℝ) * ∑ j, size I L n x (v j)^2 := by
  have ht : size I L n x (∑ j, v j) ≤ ∑ j, size I L n x (v j) := by
    simp only [size,ProductKernel.length,← FrozenIsometry.change_norm,map_sum,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le
  apply (pow_le_pow_left₀ (size_nonneg ..) ht 2).trans
  simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => size I L n x (v j)))

/-- For each cutoff the entire row is integrable in squared moving energy.
Its squared norm decays at least as the square of the inverse cutoff radius. -/
theorem row_energy (f : Fin k → Space k → Coeff I L n)
    (hm : ∀ j, Measurable (f j))
    (hf : ∀ j, Integrable (GraphCore.sq I L n (f j)) (ProductKernel.flat k)) :
    (∀ m, Integrable (GraphCore.sq I L n (row m f)) (ProductKernel.flat k)) ∧
    (∃ A : ℝ, 0 ≤ A ∧ ∀ m, (∫ x, GraphCore.sq I L n (row m f) x ∂ProductKernel.flat k) ≤ (scale m)^2*A) ∧
    Tendsto (fun m => ∫ x, GraphCore.sq I L n (row m f) x ∂ProductKernel.flat k) atTop (𝓝 0) := by
  choose B hB hbound using (fun j : Fin k => cutoff_partial_bound j)
  let W (x : Space k) := ∑ j, (B j)^2 * GraphCore.sq I L n (f j) x
  have hw : Integrable W (ProductKernel.flat k) := integrable_finset_sum _ fun j _ => (hf j).const_mul _
  have hw0 (x) : 0 ≤ W x := Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hpoint (m) (x : Space k) : GraphCore.sq I L n (row m f) x ≤ (scale m^2*(k:ℝ))*W x := by
    apply (size_sum_sq x (fun j => dbarCoord j (cutoff m) x • f j x)).trans
    rw [mul_assoc, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
    rw [show scale m^2 * W x = ∑ j, scale m^2 * (B j ^ 2 * GraphCore.sq I L n (f j) x) by simp only [W,Finset.mul_sum]]
    apply Finset.sum_le_sum
    intro j _
    simp only [size_smul,mul_pow,GraphCore.sq,← mul_assoc]
    simpa only [mul_pow] using mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hbound j m x) 2) (sq_nonneg (size I L n x (f j x)))
  have hi (m) : Integrable (GraphCore.sq I L n (row m f)) (ProductKernel.flat k) := by
    have hr : Measurable (row m f) := Finset.measurable_sum _ fun j _ =>
      (partial_continuous j (cutoff_diff m)).measurable.smul (hm j)
    apply (hw.const_mul (scale m^2*(k:ℝ))).mono'
      ((((size_continuous I L n).measurable.comp (measurable_id.prodMk hr)).pow_const 2).aestronglyMeasurable)
    exact Eventually.of_forall fun x => by
      change ‖size I L n x (row m f x)^2‖ ≤ _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpoint m x
  let A := (k:ℝ) * ∫ x, W x ∂ProductKernel.flat k
  have hb (m : ℕ) : (∫ x, GraphCore.sq I L n (row m f) x ∂ProductKernel.flat k) ≤ scale m^2*A := by
    change _ ≤ scale m^2*((k:ℝ)*_)
    rw [← mul_assoc,← integral_const_mul]
    exact integral_mono (hi m) (hw.const_mul _) (hpoint m)
  exact ⟨hi,⟨A,mul_nonneg (Nat.cast_nonneg _) (integral_nonneg hw0),hb⟩,
    squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hb (by simpa using (scale_limit.pow 2).mul_const A)⟩

end AD470.CutoffRowEnergy
