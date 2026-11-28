import AD470.GaussianMoments
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Volume on a complex Euclidean space agrees with product planar volume
in its complex coordinates. This fixes the Gaussian normalization at every dimension. -/
noncomputable section
open MeasureTheory MeasureTheory.Measure Module
open scoped ENNReal
namespace AD470.GaussianBallMeasure
abbrev E (d : ℕ) := EuclideanSpace ℂ (Fin d)
local instance (d : ℕ) : MeasurableSpace (E d) := borel (E d)
local instance (d : ℕ) : BorelSpace (E d) := ⟨rfl⟩
private theorem dimension (d : ℕ) : finrank ℝ (E d) = 2*d := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (E d)]
  simp [E]

private theorem unit_measure (d : ℕ) : volume (Metric.ball (0 : E d) 1) =
    ENNReal.ofReal (Real.pi^d / (d.factorial:ℝ)) := by
  cases d with
  | zero =>
    let B := stdOrthonormalBasis ℝ (E 0)
    haveI : IsEmpty (Fin (finrank ℝ (E 0))) := by rw [dimension]; norm_num; infer_instance
    have hvol := B.repr.symm.measurePreserving.map_eq
    rw [← hvol, volume_euclideanSpace_eq_dirac, Measure.map_dirac B.repr.symm.continuous.measurable]
    simp
  | succ d =>
    simpa using InnerProductSpace.volume_ball_of_dim_even (dimension (d+1)) (0 : E (d+1)) 1

theorem unit_volume (d : ℕ) : volume.real (Metric.ball (0 : E d) 1) = Real.pi^d / (d.factorial:ℝ) := by
  rw [Measure.real,unit_measure,ENNReal.toReal_ofReal (by positivity)]

/-- The ordinary product coordinates preserve real Lebesgue volume. -/
theorem coordinates (d : ℕ) : MeasurePreserving (WithLp.equiv 2 (Fin d → ℂ)) volume volume := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℂ)
  let μ := (volume : Measure (E d)).map e
  haveI : μ.IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  let S := {x : Fin d → ℂ | ∑ i, ‖x i‖ ^ 2 < 1}
  have hm : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_const
  have he : e ⁻¹' S = Metric.ball (0 : E d) 1 := by
    ext x
    change (∑ i, ‖x i‖^2) < 1 ↔ x ∈ Metric.ball 0 1
    rw [← PiLp.norm_sq_eq_of_L2,mem_ball_zero_iff]
    constructor <;> intro hx <;> nlinarith [norm_nonneg x]
  have hμ : μ S = ENNReal.ofReal (Real.pi^d / (d.factorial:ℝ)) := by
    rw [show μ S = volume (e ⁻¹' S) from Measure.map_apply e.continuous.measurable hm,he,unit_measure]
  have hπ : volume S = ENNReal.ofReal (Real.pi^d / (d.factorial:ℝ)) := by
    have h := Complex.volume_sum_rpow_lt_one (Fin d) (p := 2) (by norm_num)
    simpa [S,Real.rpow_two,Real.Gamma_nat_eq_factorial,show Real.Gamma (1+1) = 1 by rw [Real.Gamma_add_one (by norm_num),Real.Gamma_one,one_mul],show ∀ n : ℕ, (2:ℝ)*n/2 = n from fun _ => by ring] using h
  let c := Measure.addHaarScalarFactor μ (volume : Measure (Fin d → ℂ))
  have hc : μ = c • volume := Measure.isAddLeftInvariant_eq_smul _ _
  have hS := congrArg (fun ν : Measure (Fin d → ℂ) => ν S) hc
  change μ S = (c:ℝ≥0∞) * volume S at hS
  rw [hμ,hπ] at hS
  have hne : ENNReal.ofReal (Real.pi^d / (d.factorial:ℝ)) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hone : (c:ℝ≥0∞) = 1 := (ENNReal.mul_left_inj hne ENNReal.ofReal_ne_top).mp (by simpa using hS.symm)
  have hc1 : c = 1 := by exact_mod_cast hone
  exact ⟨e.continuous.measurable,by change μ = _; rw [hc,hc1,one_smul]⟩

/-- In complex coordinates the radially normalized Gaussian is exactly the
measure used in the polynomial moment identities. -/
theorem gaussian_coordinates (d : ℕ) :
    MeasurePreserving (WithLp.equiv 2 (Fin d → ℂ))
      (volume.withDensity (fun z : E d => ENNReal.ofReal (Real.exp (-‖z‖^2) / Real.pi^d)))
      (GaussianMoments.gaussian d) := by
  let e := WithLp.equiv 2 (Fin d → ℂ)
  have he := coordinates d
  have hρ (x : E d) : ENNReal.ofReal (Real.exp (-‖x‖^2) / Real.pi^d) =
      (GaussianMoments.density (e x) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal,GaussianMoments.density_formula,PiLp.norm_sq_eq_of_L2]
    rfl
  refine ⟨he.measurable,?_⟩
  ext S hS
  rw [Measure.map_apply he.measurable hS,withDensity_apply _ (he.measurable hS),
    GaussianMoments.gaussian,withDensity_apply _ hS]
  simp_rw [hρ]
  exact he.setLIntegral_comp_preimage hS (GaussianMoments.density_measurable d).coe_nnreal_ennreal

end AD470.GaussianBallMeasure
