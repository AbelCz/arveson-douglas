import AD470.GaussianSubmeanCore
import AD470.GaussianBallMeasure

noncomputable section
open MeasureTheory Metric
namespace AD470.GaussianSubmean
open GaussianTwist
local instance (d : ℕ) : MeasurableSpace (E d) := borel _
local instance (d : ℕ) : BorelSpace (E d) := ⟨rfl⟩
variable {d : ℕ}

theorem point (F : E d → ℂ) (hF : Differentiable ℂ F) (x : E d) :
    (‖F x‖ * half x)^2 ≤ (Real.exp 1 * (d.factorial : ℝ)) * mass F x 1 := by
  have h := point_times_volume F hF x
  rw [GaussianBallMeasure.unit_volume] at h
  have hfac : 0 < (d.factorial : ℝ) := by positivity
  have hpi : 0 < Real.pi^d := pow_pos Real.pi_pos _
  by_contra! hbad
  have hstrict := mul_lt_mul_of_pos_left hbad hpi
  nlinarith [ (div_mul_cancel₀ (Real.pi^d) hfac.ne'), mul_le_mul_of_nonneg_right h hfac.le,
    show Real.pi^d / (d.factorial:ℝ) * (‖F x‖*half x)^2 * (d.factorial:ℝ) =
      Real.pi^d * (‖F x‖*half x)^2 by field_simp ]

theorem local_bound (F : E d → ℂ) (hF : Differentiable ℂ F) (a : E d) (R : ℝ)
    (x : E d) (hx : x ∈ ball a R) :
    (‖F x‖*half x)^2 ≤ (Real.exp 1 * (d.factorial : ℝ)) * mass F a (R+1) := by
  apply (point F hF x).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply setIntegral_mono_set (integrable_ball (density_continuous hF.continuous) a (R+1))
    (Filter.Eventually.of_forall fun _ => div_nonneg (sq_nonneg _) (pow_nonneg Real.pi_pos.le _))
  exact Filter.Eventually.of_forall fun z hz => lt_of_le_of_lt (dist_triangle z x a)
    (by have h₁ : dist z x < 1 := hz; have h₂ : dist x a < R := hx; linarith)

theorem lift_input (F : E d → ℂ) (hF : Differentiable ℂ F) (a : E d) (R : ℝ) :
    ∀ x ∈ ball a R, ‖F x‖ * half x ≤ Real.sqrt ((Real.exp 1 * (d.factorial : ℝ)) * mass F a (R+1)) :=
  fun x hx => Real.le_sqrt_of_sq_le (local_bound F hF a R x hx)

def localSup (F : E d → ℂ) (a : E d) (R : ℝ) :=
  sSup ((fun z => ‖F z‖ * half z) '' ball a R)

theorem localSup_sq (F : E d → ℂ) (hF : Differentiable ℂ F) (a : E d) {R : ℝ} (hR : 0 < R) :
    (localSup F a R)^2 ≤ Real.exp 1 * (d.factorial : ℝ) * mass F a (R+1) := by
  let K := Real.exp 1 * (d.factorial : ℝ) * mass F a (R+1)
  let S := (fun z => ‖F z‖ * half z) '' ball a R
  have hS : S.Nonempty := ⟨_, a,mem_ball_self hR,rfl⟩
  have hub : ∀ y ∈ S, y ≤ Real.sqrt K := by
    rintro _ ⟨x,hx,rfl⟩
    exact lift_input F hF a R x hx
  have hpos : 0 ≤ sSup S := (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans
    (le_csSup ⟨_,hub⟩ (show ‖F a‖ * half a ∈ S from ⟨a,mem_ball_self hR,rfl⟩))
  have hK : 0 ≤ K := (sq_nonneg _).trans (local_bound F hF a R a (mem_ball_self hR))
  exact (pow_le_pow_left₀ hpos (csSup_le hS hub) 2).trans_eq (Real.sq_sqrt hK)

/-- The domain is the image of an ordinary Euclidean ball in the fixed polynomial coordinates. -/
theorem mass_coordinates (f : (Fin d → ℂ) → ℂ) (a : E d) (R : ℝ) :
    mass (fun z => f (fun i => z i)) a R =
      ∫ z in (WithLp.equiv 2 (Fin d → ℂ)) '' ball a R, ‖f z‖^2 ∂GaussianMoments.gaussian d := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℂ)
  rw [(GaussianBallMeasure.gaussian_coordinates d).setIntegral_image_emb
    e.toHomeomorph.measurableEmbedding]
  have hm : Measurable (fun z : E d => ENNReal.ofReal (Real.exp (-‖z‖^2) / Real.pi^d)) := by fun_prop
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_ball]
  apply setIntegral_congr_fun measurableSet_ball
  intro x _
  have hp : 0 ≤ Real.exp (-‖x‖^2) / Real.pi^d := by positivity
  have hs : (half x)^2 = Real.exp (-‖x‖^2) := by
    rw [half,sq,← Real.exp_add]; congr 1; ring
  change density (fun z => f (fun i => z i)) x = (ENNReal.ofReal (Real.exp (-‖x‖^2) / Real.pi^d)).toReal • ‖f (fun i => x i)‖^2
  simp only [density,mul_pow,hs,ENNReal.toReal_ofReal hp,smul_eq_mul]
  ring

theorem polynomial_local_sup (p : Poly d) (a : E d) {η : ℝ} (hη : 0 ≤ η) :
    (localSup (fun z => MvPolynomial.eval (fun i => z i) p) a (1+2*η))^2 ≤
      Real.exp 1 * (d.factorial : ℝ) *
        ∫ z in (WithLp.equiv 2 (Fin d → ℂ)) '' ball a (2+2*η),
          ‖MvPolynomial.eval z p‖^2 ∂GaussianMoments.gaussian d := by
  have hpoly : Differentiable ℂ (fun z : E d => MvPolynomial.eval (fun i => z i) p) := by
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simpa using hp.add hq
    | mul_X p i hp =>
      simpa using hp.mul (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin d => ℂ) i).differentiable
  have h := localSup_sq _ hpoly a (R := 1+2*η) (by linarith)
  rw [show 1+2*η+1 = 2+2*η by ring,
    mass_coordinates (fun z => MvPolynomial.eval z p) a (2+2*η)] at h
  exact h

end AD470.GaussianSubmean
