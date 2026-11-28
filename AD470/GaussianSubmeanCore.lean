import AD470.WeightedFirstLift
import AD470.OrbitMean
import AD470.OrbitBall

/-! Scalar input bound for Gaussian local lifting on physical Euclidean balls. -/
noncomputable section
open MeasureTheory Metric
namespace AD470.GaussianSubmean
open GaussianTwist
local instance (d : ℕ) : MeasurableSpace (E d) := borel _
local instance (d : ℕ) : BorelSpace (E d) := ⟨rfl⟩

variable {d : ℕ}

/-- The squared input with the normalized Gaussian density against real Euclidean volume. -/
def density (F : E d → ℂ) (z : E d) := (‖F z‖ * half z)^2 / Real.pi^d
def mass (F : E d → ℂ) (a : E d) (R : ℝ) := ∫ z in ball a R, density F z

theorem density_continuous {F : E d → ℂ} (h : Continuous F) : Continuous (density F) := by
  have hhalf : Continuous (half : E d → ℝ) :=
    (((continuous_norm.pow 2).neg.div_const 2).rexp)
  exact ((h.norm.mul hhalf).pow 2).div_const _

theorem integrable_ball {G : E d → ℝ} (h : Continuous G) (x : E d) (R : ℝ) :
    IntegrableOn G (ball x R) volume :=
  (h.continuousOn.integrableOn_compact (isCompact_closedBall x R)).mono_set ball_subset_closedBall

private theorem twisted_bound (F : E d → ℂ) (x z : E d) (hz : z ∈ ball x 1) :
    ‖twist x z * F z‖^2 ≤ (Real.exp 1 * Real.pi^d) * density F z := by
  have hdist : ‖z-x‖ ≤ 1 := (show ‖z-x‖ < 1 by simpa only [mem_ball,dist_eq_norm] using hz).le
  have h := WeightedFirstLift.scalar_freeze x z hdist (F z) (le_refl _)
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  have he : Real.exp ((1:ℝ)^2/2)^2 = Real.exp 1 := by rw [sq,← Real.exp_add]; norm_num
  rw [mul_pow,he] at hh
  have hpi : Real.pi^d ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  exact hh.trans_eq (by unfold density; field_simp [hpi]; ring)

theorem point_times_volume (F : E d → ℂ) (hF : Differentiable ℂ F) (x : E d) :
    volume.real (ball (0 : E d) 1) * (‖F x‖ * half x)^2 ≤ (Real.exp 1 * Real.pi^d) * mass F x 1 := by
  let g := fun z => twist x z * F z
  have hg : Differentiable ℂ g := (twist_holomorphic x).mul hF
  have hc : Continuous (fun z => ‖g z‖^2) := hg.continuous.norm.pow 2
  have hmean := OrbitBall.average_le x (‖g x‖^2) (fun z => ‖g z‖^2) hc
    (fun w _ => OrbitMean.submean_sq g hg x w)
  have hcenter : ‖g x‖ = ‖F x‖ * half x := by
    have hh := half_identity x x
    simp [half] at hh
    rw [show ‖g x‖ = ‖twist x x‖ * ‖F x‖ from norm_mul ..,mul_comm]
    exact congrArg (fun t => ‖F x‖ * t) hh
  rw [hcenter] at hmean
  have hb := setIntegral_mono_on (integrable_ball hc x 1)
    ((integrable_ball (density_continuous hF.continuous) x 1).const_mul (Real.exp 1 * Real.pi^d))
    measurableSet_ball (twisted_bound F x)
  rw [integral_const_mul] at hb
  exact hmean.trans hb

end AD470.GaussianSubmean
