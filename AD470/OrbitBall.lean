import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! Rotation of a Euclidean ball converts directional circle averages into
a volume average over that same ball. -/
noncomputable section
open MeasureTheory Set Metric
namespace AD470.OrbitBall

abbrev E (d : ℕ) := EuclideanSpace ℂ (Fin d)

local instance (d : ℕ) : MeasurableSpace (E d) := borel (E d)
local instance (d : ℕ) : BorelSpace (E d) := ⟨rfl⟩

private def rotation {d : ℕ} (t : ℝ) : E d ≃ₗᵢ[ℝ] E d where
  toFun w := circleMap 0 1 t • w
  invFun w := (circleMap 0 1 t)⁻¹ • w
  left_inv w := by
    have hn : circleMap 0 1 t ≠ 0 := norm_ne_zero_iff.mp (by simp [norm_circleMap_zero])
    simp [smul_smul,hn]
  right_inv w := by
    have hn : circleMap 0 1 t ≠ 0 := norm_ne_zero_iff.mp (by simp [norm_circleMap_zero])
    simp [smul_smul,hn]
  map_add' _ _ := smul_add _ _ _
  map_smul' c w := smul_comm _ c w
  norm_map' w := by simp [norm_smul,norm_circleMap_zero]

private theorem rotated_integral {d : ℕ} (x : E d) (G : E d → ℝ) (t : ℝ) :
    (∫ w in ball (0 : E d) 1, G (x + circleMap 0 1 t • w)) = ∫ z in ball x 1, G z := by
  let T := (rotation (d := d) t).toHomeomorph.trans (Homeomorph.addLeft x)
  have hT : MeasurePreserving T volume volume :=
    (measurePreserving_add_left volume x).comp (rotation t).measurePreserving
  have hs : T ⁻¹' ball x 1 = ball 0 1 := by
    ext w
    change dist (x + circleMap 0 1 t • w) x < 1 ↔ dist w 0 < 1
    simp [dist_eq_norm,norm_smul,norm_circleMap_zero]
  simpa only [hs] using hT.setIntegral_preimage_emb T.measurableEmbedding G (ball x 1)

/-- The hypothesis needs only the circle integral and continuity; the
function and the lower bound may have either sign. -/
theorem average_le {d : ℕ} (x : E d) (v : ℝ) (G : E d → ℝ) (hG : Continuous G)
    (h : ∀ w : E d, ‖w‖ < 1 → 2*Real.pi*v ≤
      ∫ t in Ioc 0 (2*Real.pi), G (x + circleMap 0 1 t • w)) :
    volume.real (ball (0 : E d) 1) * v ≤ ∫ z in ball x 1, G z := by
  let F (p : E d × ℝ) := G (x + circleMap 0 1 p.2 • p.1)
  have hc : Continuous F := hG.comp (continuous_const.add
    (((continuous_circleMap 0 1).comp continuous_snd).smul continuous_fst))
  have hi : Integrable F ((volume.restrict (ball 0 1)).prod (volume.restrict (Ioc 0 (2*Real.pi)))) := by
    rw [Measure.prod_restrict]
    apply (hc.continuousOn.integrableOn_compact
      ((isCompact_closedBall (0 : E d) 1).prod (isCompact_Icc (a := 0) (b := 2*Real.pi)))).mono_set
    exact Set.prod_mono ball_subset_closedBall Ioc_subset_Icc_self
  haveI : IsFiniteMeasure (volume.restrict (ball (0 : E d) 1)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hb : (∫ _ : E d in ball 0 1, 2*Real.pi*v) ≤
      ∫ w in ball (0 : E d) 1, ∫ t in Ioc 0 (2*Real.pi), G (x + circleMap 0 1 t • w) := by
    apply integral_mono_ae (integrable_const _) hi.integral_prod_left
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_ball (x := (0 : E d)))] with w hw
    exact h w (by simpa using hw)
  have he := integral_integral_swap (f := fun w t => G (x + circleMap 0 1 t • w)) hi
  rw [he] at hb
  simp_rw [rotated_integral] at hb
  simp only [setIntegral_const, smul_eq_mul,Real.volume_real_Ioc_of_le (by positivity : 0 ≤ 2*Real.pi),
    sub_zero] at hb
  by_contra! hlt
  have hlt' := mul_lt_mul_of_pos_left hlt (by positivity : 0 < 2*Real.pi)
  linarith only [hlt',hb]

end AD470.OrbitBall
