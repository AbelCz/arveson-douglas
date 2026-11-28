import AD470.GraphCore
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Convolution

/-! Compact smoothing of a distributional coordinate row using the actual
normalized product measure. -/
noncomputable section
open Complex MeasureTheory Filter
open scoped ContDiff Topology Convolution BigOperators
namespace AD470.DolbeaultMollify
open WeakDolbeault
variable {k : ℕ}

theorem flatHaar (k : ℕ) : (ProductKernel.flat k).IsAddHaarMeasure := by
  haveI : GaussianKernelBounds.area.IsAddHaarMeasure := Measure.IsAddHaarMeasure.smul
    (volume : Measure ℂ) (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr Real.pi_pos)) ENNReal.ofReal_ne_top
  haveI : SigmaFinite GaussianKernelBounds.area := by infer_instance
  unfold ProductKernel.flat
  infer_instance

attribute [local instance] flatHaar

/-- The second factor is the smooth kernel. -/
def smooth (f κ : Space k → ℂ) : Space k → ℂ :=
  f ⋆[ContinuousLinearMap.mul ℝ ℂ, ProductKernel.flat k] κ

theorem integral_formula (f κ : Space k → ℂ) (x : Space k) :
    smooth f κ x = ∫ y, f y * κ (x-y) ∂ProductKernel.flat k := rfl

theorem smooth_regular {f κ : Space k → ℂ} (hf : LocallyIntegrable f (ProductKernel.flat k))
    (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ) : ContDiff ℝ ∞ (smooth f κ) :=
  hc.contDiff_convolution_right _ hf hκ

theorem smooth_compact {f κ : Space k → ℂ} (hf : HasCompactSupport f)
    (hc : HasCompactSupport κ) : HasCompactSupport (smooth f κ) := hf.convolution _ hc

private theorem translate_compact {κ : Space k → ℂ} (hc : HasCompactSupport κ) (x : Space k) :
    HasCompactSupport (fun y => κ (x-y)) := by
  have h := hc.comp_homeomorph ((Homeomorph.neg _).trans (Homeomorph.addLeft x))
  simpa [Function.comp_def,sub_eq_add_neg] using h

theorem partial_smooth (j : Fin k) {f κ : Space k → ℂ} (hf : LocallyIntegrable f (ProductKernel.flat k))
    (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ) (x : Space k) :
    dbarCoord j (smooth f κ) x = smooth f (dbarCoord j κ) x := by
  let μ := ProductKernel.flat k
  let A := ContinuousLinearMap.mul ℝ ℂ
  have hd := (hc.hasFDerivAt_convolution_right A hf (hκ.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)) x).fderiv
  have had (v : Space k) :
      fderiv ℝ (smooth f κ) x v = ∫ y, f y * fderiv ℝ κ (x-y) v ∂μ := by
    change fderiv ℝ (f ⋆[A,μ] κ) x v = _
    rw [hd,convolution_precompR_apply A hf (hc.fderiv ℝ) (hκ.continuous_fderiv (by simp))]
    rfl
  have hi (v : Space k) : Integrable (fun y => f y * fderiv ℝ κ (x-y) v) μ :=
    integrable_test hf (((hκ.continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk continuous_const)).comp (continuous_const.sub continuous_id))
      (translate_compact (hc.fderiv_apply ℝ v) x)
  rw [integral_formula]
  unfold dbarCoord
  rw [had,had]
  simp_rw [show ∀ y : Space k, f y * ((fderiv ℝ κ (x-y) (Pi.single j 1) +
      I * fderiv ℝ κ (x-y) (Pi.single j I))/2) =
      (f y * fderiv ℝ κ (x-y) (Pi.single j 1) + I*(f y * fderiv ℝ κ (x-y) (Pi.single j I)))/2 from
      fun y => by ring]
  rw [integral_div,integral_add (hi _) ((hi _).const_mul I),integral_const_mul]

theorem partial_reflection (j : Fin k) (κ : Space k → ℂ) (hκ : ContDiff ℝ ∞ κ) (x y : Space k) :
    dbarCoord j (fun t => κ (x-t)) y = -dbarCoord j κ (x-y) := by
  have h := ((hκ.differentiable (by simp) (x-y)).hasFDerivAt).comp y
    ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
  change (fderiv ℝ (κ ∘ (fun t => x-t)) y _ + I*fderiv ℝ (κ ∘ (fun t => x-t)) y _)/2 = _
  rw [h.fderiv]
  simp only [dbarCoord,ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.zero_apply,ContinuousLinearMap.id_apply,zero_sub,ContinuousLinearMap.neg_apply,map_neg]
  ring

/-- The ordinary derivative row of the smooth convolution equals the
convolution of the *total* weak derivative. -/
theorem smooth_row {f : Fin k → Space k → ℂ} {g κ : Space k → ℂ}
    (hf : ∀ j, LocallyIntegrable (f j) (ProductKernel.flat k))
    (h : WeakRow (ProductKernel.flat k) f g) (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ)
    (x : Space k) : (∑ j, dbarCoord j (smooth (f j) κ) x) = smooth g κ x := by
  have hw := h (fun y => κ (x-y)) (hκ.comp (contDiff_const.sub contDiff_id)) (translate_compact hc x)
  simp_rw [partial_reflection _ κ hκ,mul_neg,integral_neg,Finset.sum_neg_distrib] at hw
  simpa only [partial_smooth _ (hf _) hκ hc,integral_formula,neg_inj] using hw

end AD470.DolbeaultMollify
