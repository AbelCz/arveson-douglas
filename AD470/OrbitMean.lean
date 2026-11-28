import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The circle mean on an affine complex line and its squared norm inequality. -/
noncomputable section
open MeasureTheory Complex Set
namespace AD470.OrbitMean
abbrev E (d : ℕ) := EuclideanSpace ℂ (Fin d)
variable {d : ℕ}

/-- Cauchy's formula at the center, with unnormalized angular Lebesgue measure. -/
theorem mean (f : E d → ℂ) (hf : Differentiable ℂ f) (x v : E d) :
    (∫ t in (0:ℝ)..2*Real.pi, f (x + circleMap 0 1 t • v)) = (2*Real.pi:ℂ) * f x := by
  let g (z : ℂ) := f (x + z • v)
  have hg : Differentiable ℂ g := hf.comp ((differentiable_const x).add (differentiable_id.smul_const v))
  have h := hg.differentiableOn.circleIntegral_sub_inv_smul (show (0:ℂ) ∈ Metric.ball 0 (1:ℝ) from Metric.mem_ball_self zero_lt_one)
  have he (t : ℝ) : deriv (circleMap 0 1) t • ((circleMap 0 1 t-0)⁻¹ • g (circleMap 0 1 t)) = I*g (circleMap 0 1 t) := by
    have hn : circleMap 0 1 t ≠ 0 := circleMap_ne_center one_ne_zero
    rw [deriv_circleMap,smul_eq_mul,smul_eq_mul,sub_zero]
    field_simp
    ring
  simp only [smul_eq_mul] at he
  simp only [circleIntegral,smul_eq_mul,he,intervalIntegral.integral_const_mul] at h
  apply mul_left_cancel₀ I_ne_zero
  change I * (∫ t in (0:ℝ)..2*Real.pi, g (circleMap 0 1 t)) = _
  rw [h]
  simp [g]
  ring

/-- The squared norm at the center is bounded by its normalized orbital mean. -/
theorem submean_sq (f : E d → ℂ) (hf : Differentiable ℂ f) (x v : E d) :
    (2*Real.pi)*‖f x‖^2 ≤ ∫ t in Ioc 0 (2*Real.pi), ‖f (x + circleMap 0 1 t • v)‖^2 := by
  let g (t : ℝ) := f (x + circleMap 0 1 t • v)
  have hg : Continuous g := hf.continuous.comp (continuous_const.add ((continuous_circleMap 0 1).smul continuous_const))
  have hπ := Real.two_pi_pos.le
  have hin := intervalIntegral.norm_integral_le_integral_norm (f := g) hπ (μ := volume)
  have hm := mean f hf x v
  change (∫ t in (0:ℝ)..2*Real.pi, g t) = _ at hm
  rw [hm,norm_mul] at hin
  have hnorm : ‖(2*Real.pi:ℂ)‖ = 2*Real.pi := by rw [← Complex.ofReal_ofNat,← Complex.ofReal_mul,Complex.norm_real,Real.norm_of_nonneg hπ]
  rw [hnorm] at hin
  have hpoint (t : ℝ) : (2*‖f x‖)*‖g t‖ ≤ ‖f x‖^2 + ‖g t‖^2 := by nlinarith [sq_nonneg (‖f x‖-‖g t‖)]
  have hi := intervalIntegral.integral_mono_on hπ
    ((continuous_const.mul hg.norm).intervalIntegrable (μ := volume) ..)
    ((continuous_const.add (hg.norm.pow 2)).intervalIntegrable (μ := volume) ..) (fun t _ => hpoint t)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (continuous_const.intervalIntegrable ..) ((hg.norm.pow 2).intervalIntegrable ..),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hi
  rw [← intervalIntegral.integral_of_le hπ]
  change _ ≤ ∫ t in (0:ℝ)..2*Real.pi, ‖g t‖^2
  nlinarith only [hi,mul_le_mul_of_nonneg_left hin (show 0 ≤ 2*‖f x‖ by positivity)]

end AD470.OrbitMean
