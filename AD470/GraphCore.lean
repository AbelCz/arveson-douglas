import AD470.WeakDolbeault
import AD470.ProductKernel
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L2Space

/-! Smooth expanding cutoffs in the actual Gaussian-weighted moving metric of
the fixed polynomial complex. -/
noncomputable section
open Complex MeasureTheory Filter
open scoped ContDiff Topology BigOperators
namespace AD470.GraphCore
open WeakDolbeault FixedComplex

private def baseBump (k : ℕ) : ContDiffBump (0 : Space k) := ⟨1,2,by norm_num,by norm_num⟩

private def base (k : ℕ) (x : Space k) : ℂ := ((baseBump k x : ℝ) : ℂ)

private theorem base_diff (k : ℕ) : ContDiff ℝ ∞ (base k) :=
  Complex.ofRealCLM.contDiff.comp (baseBump k).contDiff

private theorem base_compact (k : ℕ) : HasCompactSupport (base k) :=
  (baseBump k).hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero

def scale (m : ℕ) : ℝ := 1 / ((m:ℝ)+1)

theorem scale_pos (m : ℕ) : 0 < scale m := by unfold scale; positivity

theorem scale_limit : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def cutoff {k : ℕ} (m : ℕ) (x : Space k) : ℂ := base k (scale m • x)

theorem cutoff_diff {k : ℕ} (m : ℕ) : ContDiff ℝ ∞ (cutoff (k := k) m) :=
  (base_diff k).comp (contDiff_const.smul contDiff_id)

theorem cutoff_compact {k : ℕ} (m : ℕ) : HasCompactSupport (cutoff (k := k) m) :=
  (base_compact k).comp_homeomorph (Homeomorph.smulOfNeZero (scale m) (scale_pos m).ne')

theorem cutoff_one {k : ℕ} (m : ℕ) (x : Space k) (hx : ‖x‖ ≤ m+1) : cutoff m x = 1 := by
  have h : scale m • x ∈ Metric.closedBall (0 : Space k) (baseBump k).rIn := by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (scale_pos m).le]
    change 1/((m:ℝ)+1) * ‖x‖ ≤ 1
    rw [one_div,inv_mul_eq_div]
    exact (div_le_one (by positivity)).mpr hx
  simp [cutoff,base,(baseBump k).one_of_mem_closedBall h]

theorem cutoff_norm {k : ℕ} (m : ℕ) (x : Space k) : ‖cutoff m x‖ ≤ 1 := by
  change ‖((baseBump k (scale m • x) : ℝ) : ℂ)‖ ≤ 1
  rw [Complex.norm_real,Real.norm_of_nonneg (baseBump k).nonneg]
  exact (baseBump k).le_one

theorem cutoff_limit {k : ℕ} (x : Space k) : Tendsto (fun m => cutoff m x) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (Nat.ceil ‖x‖)] with m hm
  exact (cutoff_one m x (by have := (Nat.le_ceil ‖x‖).trans (Nat.cast_le.mpr hm); linarith)).symm

theorem cutoff_partial {k : ℕ} (j : Fin k) (m : ℕ) (x : Space k) :
    dbarCoord j (cutoff m) x = (scale m:ℂ) * dbarCoord j (base k) (scale m • x) := by
  have h := ((base_diff k).differentiable (by simp) (scale m • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (scale m))
  unfold dbarCoord
  change (fderiv ℝ ((base k) ∘ (fun y => scale m • y)) x _ + I *
    fderiv ℝ ((base k) ∘ (fun y => scale m • y)) x _) / 2 = _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,map_smul,Complex.real_smul]
  ring

theorem cutoff_partial_bound {k : ℕ} (j : Fin k) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m (x : Space k), ‖dbarCoord j (cutoff m) x‖ ≤ scale m * B := by
  obtain ⟨B,hB⟩ := (partial_compact j (base_compact k)).exists_bound_of_continuous
    (partial_continuous j (base_diff k))
  refine ⟨B,(norm_nonneg _).trans (hB 0),fun m x => ?_⟩
  rw [cutoff_partial,norm_mul,Complex.norm_real,Real.norm_of_nonneg (scale_pos m).le]
  exact mul_le_mul_of_nonneg_left (hB _) (scale_pos m).le

abbrev Coeff {k : ℕ} (I : Ideal (Poly k)) (L n : ℕ) := Fin (sequence I L n).source → ℂ

def size {k : ℕ} (I : Ideal (Poly k)) (L n : ℕ) (x : Space k) (v : Coeff I L n) : ℝ :=
  GaussianTwist.half ((WithLp.equiv 2 _).symm x) * ProductKernel.length I L n x v

def sq {k : ℕ} (I : Ideal (Poly k)) (L n : ℕ) (f : Space k → Coeff I L n) (x : Space k) : ℝ :=
  size I L n x (f x) ^ 2

theorem size_smul {k : ℕ} (I : Ideal (Poly k)) (L n : ℕ) (x : Space k) (c : ℂ) (v : Coeff I L n) :
    size I L n x (c • v) = ‖c‖ * size I L n x v := by
  unfold size ProductKernel.length
  rw [← FrozenIsometry.change_norm,← FrozenIsometry.change_norm,map_smul,norm_smul]
  ring

private theorem multiplier_limit {k : ℕ} (I : Ideal (Poly k)) (L n : ℕ) (f : Space k → Coeff I L n)
    (hf : Integrable (sq I L n f) (ProductKernel.flat k)) (c : ℕ → Space k → ℂ)
    (hc : ∀ m, Continuous (c m)) (B : ℝ) (hb : ∀ m x, ‖c m x‖ ≤ B)
    (ht : ∀ x, Tendsto (fun m => c m x) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ x, sq I L n (fun x => c m x • f x) x ∂ProductKernel.flat k)
      atTop (𝓝 0) := by
  have he (m : ℕ) (x : Space k) : sq I L n (fun x => c m x • f x) x = ‖c m x‖^2 * sq I L n f x := by
    simp only [sq,size_smul,mul_pow]
  simp_rw [he]
  have hlim (x : Space k) : Tendsto (fun m => ‖c m x‖^2 * sq I L n f x) atTop (𝓝 (0:ℝ)) := by
    simpa using ((ht x).norm.pow 2).mul_const (sq I L n f x)
  have hh := tendsto_integral_of_dominated_convergence (μ := ProductKernel.flat k)
    (fun x => B^2 * sq I L n f x) (F := fun m x => ‖c m x‖^2 * sq I L n f x)
    (f := fun _ => (0:ℝ)) (fun m => ((hc m).norm.pow 2).aestronglyMeasurable.mul hf.1)
    (hf.const_mul _) (fun m => Eventually.of_forall fun x => by
      change ‖‖c m x‖^2 * sq I L n f x‖ ≤ B^2 * sq I L n f x
      have hx : 0 ≤ sq I L n f x := sq_nonneg _
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg ‖c m x‖) hx)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb m x) _) (sq_nonneg _))
    (Eventually.of_forall hlim)
  simpa using hh

/-- Squared-norm convergence of the compact cutoff of any finite-energy coefficient. -/
theorem cutoff_converges {k : ℕ} (I : Ideal (Poly k)) (L n : ℕ) (f : Space k → Coeff I L n)
    (hf : Integrable (sq I L n f) (ProductKernel.flat k)) :
    Tendsto (fun m => ∫ x, sq I L n (fun x => cutoff m x • f x - f x) x ∂ProductKernel.flat k)
      atTop (𝓝 0) := by
  simpa only [sub_smul,one_smul] using multiplier_limit I L n f hf
    (fun m x => cutoff m x-1) (fun m => (cutoff_diff m).continuous.sub continuous_const)
    2 (fun m x => (norm_sub_le ..).trans (by rw [norm_one]; linarith [cutoff_norm m x]))
    (fun x => by simpa using (cutoff_limit x).sub_const 1)

/-- Every commutator summand vanishes in the same squared moving norm. -/
theorem cutoff_derivative_converges {k : ℕ} (I : Ideal (Poly k)) (L n : ℕ) (f : Space k → Coeff I L n)
    (hf : Integrable (sq I L n f) (ProductKernel.flat k)) (j : Fin k) :
    Tendsto (fun m => ∫ x, sq I L n (fun x => dbarCoord j (cutoff m) x • f x) x ∂ProductKernel.flat k)
      atTop (𝓝 0) := by
  obtain ⟨B,hB,h⟩ := cutoff_partial_bound j
  apply multiplier_limit I L n f hf _ (fun m => partial_continuous _ (cutoff_diff m)) B
  · intro m x
    apply (h m x).trans
    apply mul_le_of_le_one_left hB
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
  · intro x
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun m => h m x) (by simpa using scale_limit.mul_const B)

theorem size_continuous {k : ℕ} (I : Ideal (Poly k)) (L n : ℕ) :
    Continuous (fun p : Space k × Coeff I L n => size I L n p.1 p.2) := by
  have h : Continuous (fun x : Space k =>
      GaussianTwist.half ((WithLp.equiv 2 _).symm x)) := by
    unfold GaussianTwist.half
    exact (((PiLp.continuous_equiv_symm 2 _).norm.pow 2).neg.div_const 2).rexp
  exact (h.comp continuous_fst).mul (Real.continuous_sqrt.comp (MovingContinuity.movingSq_continuous I L n))

theorem size_nonneg {k : ℕ} (I : Ideal (Poly k)) (L n : ℕ) (x : Space k) (v : Coeff I L n) :
    0 ≤ size I L n x v := mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

theorem size_pos {k : ℕ} (I : Ideal (Poly k)) (L n : ℕ) (x : Space k) (v : Coeff I L n) (hv : v ≠ 0) :
    0 < size I L n x v := by
  unfold size ProductKernel.length
  rw [← FrozenIsometry.change_norm]
  exact mul_pos (Real.exp_pos _) (norm_pos_iff.mpr (fun h => hv
    ((FrozenIsometry.change I L x n).injective (h.trans (map_zero _).symm))))

/-- Both directions of norm equivalence are uniform on the specified compact
set, including its Gaussian density and the actual coefficient length. -/
theorem compact_comparison {k : ℕ} (I : Ideal (Poly k)) (L n : ℕ)
    (K : Set (Space k)) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ v : Coeff I L n,
      size I L n x v ≤ C*‖v‖ ∧ ‖v‖ ≤ C*size I L n x v := by
  let S := Metric.sphere (0 : Coeff I L n) 1
  have hS : IsCompact S := isCompact_sphere _ _
  let h := fun p : Space k × Coeff I L n => size I L n p.1 p.2
  have hpos : ∀ p ∈ K ×ˢ S, 0 < h p := by
    rintro ⟨x,v⟩ hp
    have hn : ‖v‖ = 1 := by simpa [S,Metric.mem_sphere] using hp.2
    exact size_pos I L n x v (fun he => by simp [he] at hn)
  obtain ⟨A,hA⟩ := (hK.prod hS).exists_bound_of_continuousOn (size_continuous I L n).continuousOn
  obtain ⟨B,hB⟩ := (hK.prod hS).exists_bound_of_continuousOn
    ((size_continuous I L n).continuousOn.inv₀ (fun p hp => (hpos p hp).ne'))
  refine ⟨max 0 (max A B),le_max_left ..,fun x hx v => ?_⟩
  let C := max 0 (max A B)
  have hAC : A ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hBC : B ≤ C := (le_max_right ..).trans (le_max_right ..)
  by_cases hv : v = 0
  · subst v
    have hzero : size I L n x 0 = 0 := by
      simpa using size_smul I L n x (0:ℂ) (0 : Coeff I L n)
    simp [hzero]
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let w : Coeff I L n := ((‖v‖:ℂ)⁻¹) • v
  have hw : ‖w‖ = 1 := by simp [w,norm_smul,Real.norm_of_nonneg, hp.ne']
  have hmem : (x,w) ∈ K ×ˢ S := ⟨hx,by simpa [S,Metric.mem_sphere] using hw⟩
  have hhi := (hA (x,w) hmem).trans hAC
  have hlo := (hB (x,w) hmem).trans hBC
  have hwp := hpos _ hmem
  change 0 < size I L n x w at hwp
  change ‖size I L n x w‖ ≤ C at hhi
  change ‖(size I L n x w)⁻¹‖ ≤ C at hlo
  rw [Real.norm_of_nonneg hwp.le] at hhi
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hwp.le)] at hlo
  have hlow : 1 ≤ C * size I L n x w := (div_le_iff₀ hwp).mp (by simpa [one_div] using hlo)
  have he : size I L n x w = size I L n x v / ‖v‖ := by
    dsimp only [w]
    rw [size_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hp.le,div_eq_inv_mul]
  rw [he] at hhi hlow
  refine ⟨(div_le_iff₀ hp).mp hhi,?_⟩
  rw [← mul_div_assoc,le_div_iff₀ hp,one_mul] at hlow
  exact hlow

theorem finite_compacts (k : ℕ) : IsFiniteMeasureOnCompacts (ProductKernel.flat k) := by
  haveI : IsFiniteMeasureOnCompacts GaussianKernelBounds.area :=
    IsFiniteMeasureOnCompacts.smul volume ENNReal.ofReal_ne_top
  haveI : SigmaFinite GaussianKernelBounds.area := by
    apply Measure.sigmaFinite_of_le (volume : Measure ℂ)
    intro S
    change ENNReal.ofReal (Real.pi⁻¹) * volume S ≤ volume S
    exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr ((inv_le_one₀ Real.pi_pos).mpr (by linarith [Real.two_le_pi])))
  unfold ProductKernel.flat
  infer_instance

/-- A finite moving-energy coefficient lies in ordinary local L², including
all centers and all levels of the complex. -/
theorem memLp_compact {k : ℕ} (I : Ideal (Poly k)) (L n : ℕ) (f : Space k → Coeff I L n)
    (hm : Measurable f) (hf : Integrable (sq I L n f) (ProductKernel.flat k))
    (K : Set (Space k)) (hK : IsCompact K) : MemLp f 2 ((ProductKernel.flat k).restrict K) := by
  obtain ⟨C,hC,h⟩ := compact_comparison I L n K hK
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  apply (hf.integrableOn.const_mul (C^2)).mono' ((hm.norm.pow_const 2).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simpa only [sq,mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (h x hx (f x)).2 2

theorem locallyIntegrable_of_energy {k : ℕ} (I : Ideal (Poly k)) (L n : ℕ) (f : Space k → Coeff I L n)
    (hm : Measurable f) (hf : Integrable (sq I L n f) (ProductKernel.flat k)) :
    LocallyIntegrable f (ProductKernel.flat k) := by
  haveI := finite_compacts k
  apply locallyIntegrable_iff.mpr
  intro K hK
  haveI : IsFiniteMeasure ((ProductKernel.flat k).restrict K) :=
    ⟨by simpa using hK.measure_lt_top (μ := ProductKernel.flat k)⟩
  exact (memLp_compact I L n f hm hf K hK).integrable (by norm_num)

end AD470.GraphCore
