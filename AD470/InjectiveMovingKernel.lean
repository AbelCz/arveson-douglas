import AD470.GaussianKernelBounds
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A fixed-coordinate formulation of the one-variable estimate for moving
    jet norms. Only the scalar length field is required to be measurable. -/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace AD470.InjectiveMovingKernel
open GaussianKernelBounds

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace F] in
/-- For each center separately the continuous injection commutes with integration
    and detects integrability. Its lower bound can depend arbitrarily on the center. -/
theorem integrable_iff_length (J : E →L[ℂ] F) (hJ : Function.Injective J)
    (f : ℂ → E) (hf : StronglyMeasurable f) :
    Integrable f area ↔ Integrable (fun w => ‖J (f w)‖) area := by
  obtain ⟨_,_,hlow⟩ := J.toLinearMap.injective_iff_antilipschitz.mp hJ
  rw [← J.lipschitz.integrable_comp_iff_of_antilipschitz hlow J.map_zero]
  exact (integrable_norm_iff (J.continuous.comp_stronglyMeasurable hf).aestronglyMeasurable).symm

/-- Scalar length measurability and comparison for the very same source vector
    at two centers suffice for the moving L² bound. No joint assumption on J
    as a linear-map-valued function is used. -/
theorem moving_kernel (K : Kind) (J : ℂ → E →L[ℂ] F) (hinj : ∀ z, Function.Injective (J z))
    (hN : Measurable (fun p : ℂ × E => ‖J p.1 p.2‖))
    (L : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hchange : ∀ z w v, ‖J z v‖ ≤ C * (1+‖z-w‖)^L * ‖J w v‖)
    (f : ℂ → E) (hf : Measurable f) (h2 : MemLp (fun w => ‖J w (f w)‖) 2 area) :
    let H (z w : ℂ) := K.kernel z w • f w
    let U (z : ℂ) := ∫ w, H z w ∂area
    (∀ᵐ z ∂area, Integrable (H z) area ∧ Integrable (fun w => ‖J z (H z w)‖) area) ∧
    MemLp (fun z => ‖J z (U z)‖) 2 area ∧
    (∫⁻ z, ‖J z (U z)‖ₑ^2 ∂area) ≤
      (ENNReal.ofReal C * ENNReal.ofReal (mass L K.q))^2 * ∫⁻ w, ‖J w (f w)‖ₑ^2 ∂area := by
  let H (z w : ℂ) := K.kernel z w • f w
  let V (z w : ℂ) := ‖J z (H z w)‖
  let U (z : ℂ) := ∫ w, H z w ∂area
  let g (w : ℂ) := ENNReal.ofReal C * ‖J w (f w)‖ₑ
  haveI : SFinite area := by unfold area; infer_instance
  have hH : Measurable (Function.uncurry H) := K.measurable_kernel.smul (hf.comp measurable_snd)
  have hV : Measurable (Function.uncurry V) := hN.comp (measurable_fst.prodMk hH)
  have hread : Measurable (fun w => ‖J w (f w)‖ₑ) := by
    simp only [← ofReal_norm_eq_enorm]
    exact (hN.comp (measurable_id.prodMk hf)).ennreal_ofReal
  have hg : Measurable g := measurable_const.mul hread
  have he : (∫⁻ w, (g w)^2 ∂area) = (ENNReal.ofReal C)^2 * ∫⁻ w, ‖J w (f w)‖ₑ^2 ∂area := by
    simp only [g, mul_pow, lintegral_const_mul _ (hread.pow_const 2)]
  have hin : (∫⁻ w, ‖J w (f w)‖ₑ^2 ∂area) < ⊤ := by
    simpa using lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num) h2.2
  have h2g : (∫⁻ w, (g w)^2 ∂area) < ⊤ := he.trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hin)
  have hq : -2 < K.q := by cases K <;> norm_num [Kind.q]
  have hdom (z w : ℂ) : ‖V z w‖ₑ ≤ ENNReal.ofReal (radial K.q L (z-w)) * g w := by
    have h := mul_le_mul_of_nonneg_left (hchange z w (f w)) (norm_nonneg (K.kernel z w))
    have h' : V z w ≤ radial K.q L (z-w) * (C * ‖J w (f w)‖) := by
      unfold V H
      rw [map_smul, norm_smul, ← K.profile]
      linarith only [h]
    simpa only [V, g, ← ofReal_norm_eq_enorm, Real.norm_of_nonneg (norm_nonneg _),
      ENNReal.ofReal_mul (radial_nonneg _ _ _), ENNReal.ofReal_mul hC] using ENNReal.ofReal_le_ofReal h'
  obtain ⟨habs,hmem,hbound⟩ := radial_bochner hq L V hV.stronglyMeasurable g hg h2g hdom
  have hrows : ∀ᵐ z ∂area, Integrable (H z) area ∧ Integrable (V z) area :=
    habs.mono (fun z hz => ⟨(integrable_iff_length (J z) (hinj z) _ (hH.comp
      (measurable_const.prodMk measurable_id)).stronglyMeasurable).mpr hz, hz⟩)
  have hmono : ∀ᵐ z ∂area, ‖J z (U z)‖ ≤ ‖∫ w, V z w ∂area‖ := by
    filter_upwards [hrows] with z hz
    unfold U
    rw [← (J z).integral_comp_comm hz.1]
    exact (norm_integral_le_integral_norm _).trans (Real.le_norm_self _)
  have hvol : Measurable (fun z => ‖J z (U z)‖) :=
    hN.comp (measurable_id.prodMk hH.stronglyMeasurable.integral_prod_right.measurable)
  refine ⟨hrows,hmem.mono hvol.aestronglyMeasurable ?_,?_⟩
  · simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hmono
  · have hem : (∫⁻ z, ‖J z (U z)‖ₑ^2 ∂area) ≤ (∫⁻ z, ‖∫ w, V z w ∂area‖ₑ^2 ∂area) :=
      lintegral_mono_ae (hmono.mono (fun z hz => pow_le_pow_left'
        (by simpa only [ofReal_norm_eq_enorm] using ENNReal.ofReal_le_ofReal hz) 2))
    rw [he] at hbound
    exact hem.trans (by simpa only [mul_pow, mul_assoc, mul_left_comm, mul_comm] using hbound)

end AD470.InjectiveMovingKernel
