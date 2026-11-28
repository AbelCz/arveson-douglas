import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Complex.RealDeriv

/-! The real differential of a complex-valued function, in the polar
coordinates used for the fundamental solution of the Cauchy operator. -/
noncomputable section
open MeasureTheory Complex Real
open scoped ComplexConjugate
namespace AD470.PolarDerivatives

def dbar (f : ℂ → ℂ) (z : ℂ) : ℂ := (fderiv ℝ f z 1 + I * fderiv ℝ f z I) / 2
def unit (θ : ℝ) : ℂ := Complex.exp ((θ:ℂ)*I)
def polar (r θ : ℝ) : ℂ := (r:ℂ)*unit θ
def radial (f : ℂ → ℂ) (r θ : ℝ) : ℂ := fderiv ℝ f (polar r θ) (unit θ)
def angular (f : ℂ → ℂ) (r θ : ℝ) : ℂ := fderiv ℝ f (polar r θ) (r • (I * unit θ))

theorem norm_unit (θ : ℝ) : ‖unit θ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem norm_polar (r θ : ℝ) : ‖polar r θ‖ = |r| := by simp [polar,norm_unit]
theorem polar_symm (r θ : ℝ) : Complex.polarCoord.symm (r,θ) = polar r θ := by
  simp [Complex.polarCoord_symm_apply,polar,unit,Complex.exp_mul_I]

theorem continuous_polar : Continuous (fun p : ℝ × ℝ => polar p.1 p.2) := by unfold polar unit; fun_prop

theorem continuous_dbar (f : ℂ → ℂ) (hf : ContDiff ℝ 1 f) : Continuous (dbar f) := by
  unfold dbar
  exact (((hf.continuous_fderiv_apply le_rfl).comp (continuous_id.prodMk continuous_const)).add
    (continuous_const.mul ((hf.continuous_fderiv_apply le_rfl).comp
      (continuous_id.prodMk continuous_const)))).div_const _

theorem dbar_translate (f : ℂ → ℂ) (a z : ℂ) (hf : DifferentiableAt ℝ f (a+z)) :
    dbar (fun x => f (a+x)) z = dbar f (a+z) := by
  have h := hf.hasFDerivAt.comp z ((hasFDerivAt_id z).const_add a)
  change (fderiv ℝ (f ∘ (fun x => a+x)) z 1 + I * fderiv ℝ (f ∘ (fun x => a+x)) z I)/2 = _
  rw [h.fderiv]
  rfl

theorem continuous_radial (f : ℂ → ℂ) (hf : ContDiff ℝ 1 f) :
    Continuous (fun p : ℝ × ℝ => radial f p.1 p.2) := by
  have hu : Continuous (fun p : ℝ × ℝ => unit p.2) := by unfold unit; fun_prop
  exact (hf.continuous_fderiv_apply le_rfl).comp (continuous_polar.prodMk hu)

theorem continuous_angular (f : ℂ → ℂ) (hf : ContDiff ℝ 1 f) :
    Continuous (fun p : ℝ × ℝ => angular f p.1 p.2) := by
  have hu : Continuous (fun p : ℝ × ℝ => p.1 • (I * unit p.2)) := by unfold unit; fun_prop
  exact (hf.continuous_fderiv_apply le_rfl).comp (continuous_polar.prodMk hu)

private theorem split_real (T : ℂ →L[ℝ] ℂ) (v : ℂ) :
    T v = (v.re:ℂ)*T 1 + (v.im:ℂ)*T I := by
  have he : v.re • (1:ℂ) + v.im • I = v := by simp [Complex.real_smul]
  calc
    T v = T (v.re • (1:ℂ) + v.im • I) := congrArg _ he.symm
    _ = _ := by rw [map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul]

theorem rotated (T : ℂ →L[ℝ] ℂ) (v : ℂ) :
    T v + I * T (I*v) = conj v * (T 1 + I*T I) := by
  rw [split_real T v,split_real T (I*v)]
  have hc : conj v = (v.re:ℂ) - (v.im:ℂ)*I := RCLike.conj_eq_re_sub_im _
  rw [hc]
  simp only [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,
    Complex.mul_im,zero_add,Complex.ofReal_neg]
  linear_combination v.im * T I * Complex.I_sq

theorem polar_identity (f : ℂ → ℂ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    (r:ℂ)*(dbar f (polar r θ)/polar r θ) =
      (radial f r θ + I/(r:ℂ)*angular f r θ)/2 := by
  let T := fderiv ℝ f (polar r θ)
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hu : unit θ ≠ 0 := Complex.exp_ne_zero _
  have hj : unit θ * conj (unit θ) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_unit]; norm_num
  change (r:ℂ)*(((T 1 + I*T I)/2)/((r:ℂ)*unit θ)) = (T (unit θ) + I/(r:ℂ)*T (r • (I*unit θ)))/2
  rw [map_smul,Complex.real_smul,show I/(r:ℂ)*((r:ℂ)*T (I*unit θ)) = I*T (I*unit θ) by field_simp; ring,
    rotated]
  have hi : conj (unit θ) = (unit θ)⁻¹ := by
    apply (mul_left_cancel₀ hu)
    rw [hj,mul_inv_cancel₀ hu]
  rw [hi]
  field_simp [hr',hu]
  ring

theorem radial_deriv (f : ℂ → ℂ) (hf : ContDiff ℝ 1 f) (r θ : ℝ) :
    HasDerivAt (fun t => f (polar t θ)) (radial f r θ) r := by
  have h : HasDerivAt (fun t => polar t θ) (unit θ) r := by
    simpa [polar] using ((ofRealCLM.hasDerivAt (x := r)).mul_const (unit θ))
  exact ((hf.differentiable le_rfl (polar r θ)).hasFDerivAt).comp_hasDerivAt r h

theorem angular_deriv (f : ℂ → ℂ) (hf : ContDiff ℝ 1 f) (r θ : ℝ) :
    HasDerivAt (fun t => f (polar r t)) (angular f r θ) θ := by
  apply ((hf.differentiable le_rfl (polar r θ)).hasFDerivAt).comp_hasDerivAt
  change HasDerivAt (fun t => polar r t) _ θ
  simpa [polar,unit,circleMap,Complex.real_smul,mul_comm,mul_left_comm,mul_assoc,Function.comp_def] using
    (show HasDerivAt (fun t => circleMap 0 r t) _ θ from hasDerivAt_circleMap 0 r θ)

theorem radial_integral (f : ℂ → ℂ) (hf : ContDiff ℝ 1 f) (θ l u : ℝ) :
    (∫ r in l..u, radial f r θ) = f (polar u θ)-f (polar l θ) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => radial_deriv f hf r θ)
    (((continuous_radial f hf).comp (continuous_id.prodMk continuous_const)).intervalIntegrable ..)

theorem angular_integral (f : ℂ → ℂ) (hf : ContDiff ℝ 1 f) (r : ℝ) :
    (∫ θ in (-Real.pi)..Real.pi, angular f r θ) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => angular_deriv f hf r θ)
    (((continuous_angular f hf).comp (continuous_const.prodMk continuous_id)).intervalIntegrable ..)]
  simp [polar,unit,Complex.ofReal_neg,neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I]

end AD470.PolarDerivatives
