import AD470.PolarDerivatives
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Distributional Dolbeault rows on finite products of complex lines. Signed
exterior coefficients can be supplied in a row even if their individual weak
derivatives are not locally integrable functions. -/
noncomputable section
open MeasureTheory Complex Filter
open scoped ContDiff Topology BigOperators
namespace AD470.WeakDolbeault

abbrev Space (k : ℕ) := Fin k → ℂ

def dbarCoord {k : ℕ} (j : Fin k) (φ : Space k → ℂ) (x : Space k) : ℂ :=
  (fderiv ℝ φ x (Pi.single j 1) + I * fderiv ℝ φ x (Pi.single j I)) / 2

theorem partial_continuous {k : ℕ} (j : Fin k) {φ : Space k → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (dbarCoord j φ) := by
  unfold dbarCoord
  exact (((hφ.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)).add
    (continuous_const.mul ((hφ.continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk continuous_const)))).div_const _

theorem partial_compact {k : ℕ} (j : Fin k) {φ : Space k → ℂ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (dbarCoord j φ) := by
  have h := (hφ.fderiv_apply ℝ (Pi.single j (1:ℂ))).add
    ((hφ.fderiv_apply ℝ (Pi.single j I)).mul_left (f := fun _ => I))
  simpa only [dbarCoord,div_eq_mul_inv] using h.mul_right (f' := fun _ => (2:ℂ)⁻¹)

theorem partial_mul {k : ℕ} (j : Fin k) (φ ψ : Space k → ℂ) (x : Space k)
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    dbarCoord j (fun y => φ y * ψ y) x = φ x * dbarCoord j ψ x + dbarCoord j φ x * ψ x := by
  simp only [dbarCoord,fderiv_mul hφ hψ,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem integrable_test {k : ℕ} {μ : Measure (Space k)} {f φ : Space k → ℂ}
    (hf : LocallyIntegrable f μ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun x => f x * φ x) μ := by
  have hnorm : LocallyIntegrable (fun x => ‖f x‖) μ := fun x =>
    (hf x).imp fun _ h => ⟨h.1,h.2.norm⟩
  have h := hnorm.integrable_smul_left_of_hasCompactSupport hφ.norm hc.norm
  apply h.mono' (hf.aestronglyMeasurable.mul hφ.aestronglyMeasurable)
  exact Eventually.of_forall fun x => by simp [norm_mul,smul_eq_mul,mul_comm]

/-- A single distributional row of the Dolbeault operator, relative to the
specified measure. Taking Euclidean volume or its constant normalization
gives the usual distributional row. -/
def WeakRow {k : ℕ} (μ : Measure (Space k)) (f : Fin k → Space k → ℂ) (g : Space k → ℂ) : Prop :=
  ∀ φ : Space k → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∑ j, ∫ x, f j x * dbarCoord j φ x ∂μ) = -(∫ x, g x * φ x ∂μ)

/-- A single-coordinate weak derivative. -/
def WeakPartial {k : ℕ} (μ : Measure (Space k)) (j : Fin k) (f g : Space k → ℂ) : Prop :=
  ∀ φ : Space k → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, f x * dbarCoord j φ x ∂μ) = -(∫ x, g x * φ x ∂μ)

/-- The exact compact cutoff rule for a weak row. Only its total derivative
enters the hypotheses. -/
theorem cutoff_row {k : ℕ} {μ : Measure (Space k)} {f : Fin k → Space k → ℂ} {g χ : Space k → ℂ}
    (hf : ∀ j, LocallyIntegrable (f j) μ) (hg : LocallyIntegrable g μ) (h : WeakRow μ f g)
    (hχ : ContDiff ℝ ∞ χ) :
    WeakRow μ (fun j x => χ x * f j x)
      (fun x => χ x * g x + ∑ j, dbarCoord j χ x * f j x) := by
  intro φ hφ hc
  have hw := h (fun x => χ x * φ x) (hχ.mul hφ) hc.mul_left
  have h₁ (j : Fin k) : Integrable (fun x => f j x * (χ x * dbarCoord j φ x)) μ :=
    integrable_test (hf _) (hχ.continuous.mul (partial_continuous _ hφ)) (partial_compact _ hc).mul_left
  have h₂ (j : Fin k) : Integrable (fun x => f j x * (dbarCoord j χ x * φ x)) μ :=
    integrable_test (hf _) ((partial_continuous _ hχ).mul hφ.continuous) hc.mul_left
  have h₃ : Integrable (fun x => g x * (χ x * φ x)) μ :=
    integrable_test hg (hχ.continuous.mul hφ.continuous) hc.mul_left
  have hi (j : Fin k) : (∫ x, f j x * dbarCoord j (fun y => χ y * φ y) x ∂μ) =
      (∫ x, f j x * (χ x * dbarCoord j φ x) ∂μ) + ∫ x, f j x * (dbarCoord j χ x * φ x) ∂μ := by
    simp_rw [partial_mul j χ φ _ (hχ.differentiable (by simp) _) (hφ.differentiable (by simp) _),mul_add]
    exact integral_add (h₁ _) (h₂ _)
  simp_rw [hi] at hw
  rw [Finset.sum_add_distrib] at hw
  have h₄ : Integrable (fun x => ∑ j, f j x * (dbarCoord j χ x * φ x)) μ :=
    integrable_finset_sum _ fun j _ => h₂ j
  have hr : (fun x => (χ x * g x + ∑ j, dbarCoord j χ x * f j x) * φ x) =
      (fun x => g x * (χ x * φ x) + ∑ j, f j x * (dbarCoord j χ x * φ x)) := by
    funext x
    simp only [add_mul,Finset.sum_mul,mul_assoc,mul_left_comm]
  rw [hr,integral_add h₃ h₄,integral_finset_sum _ (fun j _ => h₂ j)]
  convert (eq_neg_of_add_eq_zero_left (show (∑ j, ∫ x, f j x * (χ x * dbarCoord j φ x) ∂μ) +
      ((∫ x, g x * (χ x * φ x) ∂μ) + ∑ j, ∫ x, f j x * (dbarCoord j χ x * φ x) ∂μ) = 0 by
    linear_combination hw)) using 1
  simp only [mul_assoc,mul_left_comm]

end AD470.WeakDolbeault
