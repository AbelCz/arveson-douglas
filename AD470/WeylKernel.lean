import AD470.WeylMollifier
import AD470.OrbitMean
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! A normalized smooth compact kernel invariant under simultaneous complex
rotations. Its convolution reproduces every entire function pointwise. -/
noncomputable section
open Complex MeasureTheory Set Filter
open scoped ContDiff BigOperators Topology Convolution
namespace AD470.Weyl
open WeakDolbeault DolbeaultMollify
attribute [local instance] DolbeaultMollify.flatHaar
variable {d : ℕ}

private abbrev e (d : ℕ) := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin d => ℂ)
private def raw (x : Space d) := (ContDiffBumpBase.ofInnerProductSpace (EuclideanSpace ℂ (Fin d))).toFun
  2 ((e d).symm x)

private theorem raw_smooth : ContDiff ℝ ∞ (@raw d) := by
  let b := ContDiffBumpBase.ofInnerProductSpace (EuclideanSpace ℂ (Fin d))
  have h := b.smooth.comp_contDiff (f := fun z : Space d => ((2:ℝ),(e d).symm z))
    (contDiff_const.prodMk (((e d).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff))
    (fun _ => ⟨by norm_num, Set.mem_univ _⟩)
  exact h

private theorem raw_compact : HasCompactSupport (@raw d) := by
  let b := ContDiffBumpBase.ofInnerProductSpace (EuclideanSpace ℂ (Fin d))
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : EuclideanSpace ℂ (Fin d)) 2).image (e d).continuous)
  intro x hx
  have he : (e d).symm x ∈ Function.support (b.toFun 2) := hx
  rw [b.support 2 (by norm_num)] at he
  exact ⟨_,Metric.ball_subset_closedBall he,(e d).apply_symm_apply x⟩

private theorem raw_positive : 0 < ∫ x, @raw d x ∂ProductKernel.flat d := by
  apply integral_pos_of_integrable_nonneg_nonzero raw_smooth.continuous
    (raw_smooth.continuous.integrable_of_hasCompactSupport raw_compact)
    (fun x => (ContDiffBumpBase.ofInnerProductSpace _).mem_Icc _ _ |>.1) (x := 0)
  have h : raw (0 : Space d) = 1 := (ContDiffBumpBase.ofInnerProductSpace _).eq_one 2
    (by norm_num) _ (by simp)
  exact h.trans_ne one_ne_zero

def kernel (d : ℕ) (x : Space d) : ℂ := ↑(raw x / ∫ y, raw y ∂ProductKernel.flat d)

theorem kernel_smooth (d : ℕ) : ContDiff ℝ ∞ (kernel d) :=
  Complex.ofRealCLM.contDiff.comp (raw_smooth.div_const _)

theorem kernel_compact (d : ℕ) : HasCompactSupport (kernel d) := by
  apply HasCompactSupport.comp_left (g := Complex.ofReal) _ Complex.ofReal_zero
  simp only [div_eq_mul_inv]
  exact raw_compact.mul_right

theorem kernel_one (d : ℕ) : (∫ x, kernel d x ∂ProductKernel.flat d) = 1 := by
  simp only [kernel, integral_complex_ofReal,integral_div,div_self raw_positive.ne',Complex.ofReal_one]

private theorem rotation_kernel (t : ℝ) (x : Space d) :
    kernel d (circleMap 0 1 t • x) = kernel d x := by
  simp only [kernel,raw,ContDiffBumpBase.ofInnerProductSpace,map_smul,norm_smul,
    norm_circleMap_zero,abs_one,one_mul]

private def scalarRot (t : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := circleMap 0 1 t * z
  invFun z := (circleMap 0 1 t)⁻¹ * z
  left_inv z := inv_mul_cancel_left₀ (circleMap_ne_center one_ne_zero) z
  right_inv z := mul_inv_cancel_left₀ (circleMap_ne_center one_ne_zero) z
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := by simp [Complex.real_smul]; ring
  norm_map' _ := by simp [norm_mul,norm_circleMap_zero]

private theorem rot_preserves (t : ℝ) : MeasurePreserving
    (fun x : Space d => circleMap 0 1 t • x) (ProductKernel.flat d) (ProductKernel.flat d) := by
  haveI : GaussianKernelBounds.area.IsAddHaarMeasure := Measure.IsAddHaarMeasure.smul
    (volume : Measure ℂ) (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr Real.pi_pos)) ENNReal.ofReal_ne_top
  have hr : MeasurePreserving (scalarRot t) GaussianKernelBounds.area GaussianKernelBounds.area :=
    ⟨(scalarRot t).continuous.measurable, by
      simp only [GaussianKernelBounds.area,Measure.map_smul,(scalarRot t).measurePreserving.map_eq]⟩
  exact measurePreserving_pi _ _ fun _ => hr

private theorem angular (f : Space d → ℂ) (hf : Differentiable ℂ f) (x z : Space d) :
    (∫ t in Ioc 0 (2*Real.pi), f (x-circleMap 0 1 t • z)) = (2*Real.pi:ℂ) * f x := by
  let g (w : EuclideanSpace ℂ (Fin d)) := f (e d w)
  have hg : Differentiable ℂ g := hf.comp (e d).differentiable
  have h := OrbitMean.mean g hg ((e d).symm x) (-((e d).symm z))
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le] at h
  simpa only [g,map_add,map_smul,map_neg,smul_neg,sub_eq_add_neg,(e d).apply_symm_apply] using h

/-- A compactly supported radial convolution fixes every entire field,
independently of its growth at infinity. -/
theorem reproduces (f : Space d → ℂ) (hf : Differentiable ℂ f) (x : Space d) :
    smooth f (kernel d) x = f x := by
  let μ := ProductKernel.flat d
  let K := tsupport (kernel d)
  let F (p : Space d × ℝ) := f (x - circleMap 0 1 p.2 • p.1) * kernel d p.1
  have hc : Continuous F := (hf.continuous.comp (continuous_const.sub
    (((continuous_circleMap 0 1).comp continuous_snd).smul continuous_fst))).mul
    ((kernel_smooth d).continuous.comp continuous_fst)
  have hi : Integrable F ((μ.restrict K).prod (volume.restrict (Ioc 0 (2*Real.pi)))) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact ((kernel_compact d).prod
      (isCompact_Icc (a := (0:ℝ)) (b := 2*Real.pi)))).mono_set
        (Set.prod_mono Subset.rfl Ioc_subset_Icc_self)
  have hfixed (t : ℝ) : (∫ z in K, F (z,t) ∂μ) = smooth f (kernel d) x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
      simp only [F,image_eq_zero_of_nmem_tsupport hz,mul_zero])]
    let g (z : Space d) := f (x-z) * kernel d z
    have hrot := (rot_preserves (d := d) t).integral_comp
      (Homeomorph.smulOfNeZero (circleMap 0 1 t) (circleMap_ne_center one_ne_zero) :
        Space d ≃ₜ Space d).measurableEmbedding g
    simpa only [F,g,rotation_kernel,smooth,convolution_eq_swap,ContinuousLinearMap.mul_apply'] using hrot
  have hsw := integral_integral_swap (f := fun z t => F (z,t)) hi
  have hang (z : Space d) : (∫ t in Ioc 0 (2*Real.pi), F (z,t)) =
      ((2*Real.pi:ℂ)*f x)*kernel d z := by
    simp only [F,integral_mul_const,angular f hf]
  simp_rw [hang,hfixed] at hsw
  rw [integral_const_mul,setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ hz => image_eq_zero_of_nmem_tsupport hz),kernel_one,mul_one,setIntegral_const,
    Real.volume_real_Ioc_of_le Real.two_pi_pos.le,sub_zero,Complex.real_smul] at hsw
  exact mul_left_cancel₀ (show (2*Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.two_pi_pos.ne')
    (by simpa using hsw.symm)

end AD470.Weyl
