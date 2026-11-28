import AD470.LatticePartition
import AD470.WeakDolbeault

/-! Physical partition functions in the product coordinates used by the
distributional Dolbeault rows. -/
noncomputable section
open Complex Metric Filter Set Function
open scoped BigOperators Topology ContDiff
namespace AD470.CechFormsWeights
open WeakDolbeault LatticeCover
variable {d : ℕ} {η : ℝ}

def chart (d : ℕ) : Space d ≃L[ℝ] E d := (PiLp.continuousLinearEquiv 2 ℝ _).symm
def physical (x : Space d) : E d := chart d x
def χ (hη : 0 < η) (a : Index d) (x : Space d) : ℂ := LatticePartition.weight hη a (physical x)
def dx (hη : 0 < η) (a : Index d) (j : Fin d) (x : Space d) : ℂ := dbarCoord j (χ hη a) x

theorem smooth (hη : 0 < η) (a : Index d) : ContDiff ℝ ∞ (χ hη a) :=
  ofRealCLM.contDiff.comp ((LatticePartition.smooth hη a).comp (chart d).contDiff)

theorem smooth_dx (hη : 0 < η) (a : Index d) (j : Fin d) : ContDiff ℝ ∞ (dx hη a j) := by
  have h := (smooth hη a).contDiff_fderiv_apply (m := ∞) (by simp)
  unfold dx dbarCoord
  exact (((h.comp (contDiff_id.prodMk contDiff_const)).add
    (contDiff_const.mul (h.comp (contDiff_id.prodMk contDiff_const)))).div_const _)

def region (η : ℝ) (a : Index d) := {x : Space d | dist (physical x) (LatticePartition.node η a) ≤ 3*η/4}

theorem region_closed (η : ℝ) (a : Index d) : IsClosed (region η a) :=
  isClosed_le ((chart d).continuous.dist continuous_const) continuous_const

theorem χ_support (hη : 0 < η) (a : Index d) : tsupport (χ hη a) ⊆ region η a := by
  apply closure_minimal _ (region_closed η a)
  intro x hx
  by_contra hn
  have hz : LatticePartition.weight hη a (physical x) = 0 := by
    apply image_eq_zero_of_nmem_tsupport
    exact fun h => hn (LatticePartition.tsupport_closedBall hη a h)
  exact hx (by simp [χ,hz])

theorem dx_support (hη : 0 < η) (a : Index d) (j : Fin d) : tsupport (dx hη a j) ⊆ region η a := by
  apply closure_minimal _ (region_closed η a)
  intro x hx
  by_contra hn
  have h := fderiv_of_not_mem_tsupport ℝ (fun h => hn (χ_support hη a h))
  exact hx (by simp [dx,dbarCoord,h])

theorem χ_norm (hη : 0 < η) (a : Index d) (x : Space d) : ‖χ hη a x‖ ≤ 1 := by
  rw [χ,Complex.norm_real,Real.norm_of_nonneg (LatticePartition.nonneg hη a _)]
  exact LatticePartition.le_one hη a _

theorem dx_bound (d : ℕ) (hη : 0 < η) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ (a : Index d) (j : Fin d) (x : Space d), ‖dx hη a j x‖ ≤ B := by
  obtain ⟨M,hM,hm⟩ := LatticePartition.first_derivative_bound d hη
  let B := ‖ofRealCLM‖*(M*‖(chart d).toContinuousLinearMap‖)
  refine ⟨B,mul_nonneg (norm_nonneg _) (mul_nonneg hM (norm_nonneg _)),fun a j x => ?_⟩
  have hc := ((LatticePartition.smooth hη a).differentiable (by simp) (physical x)).hasFDerivAt.comp x
    ((chart d).hasFDerivAt (x := x))
  have hF : HasFDerivAt (χ hη a) (ofRealCLM.comp ((fderiv ℝ (LatticePartition.weight hη a) (physical x)).comp (chart d).toContinuousLinearMap)) x :=
    (ofRealCLM.hasFDerivAt (x := LatticePartition.weight hη a (physical x))).comp (f := LatticePartition.weight hη a ∘ physical) x hc
  have hd : ‖fderiv ℝ (χ hη a) x‖ ≤ B := by
    rw [hF.fderiv]
    apply (ContinuousLinearMap.opNorm_comp_le ..).trans
    exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le ..).trans
      (mul_le_mul_of_nonneg_right (hm a _) (norm_nonneg _))) (norm_nonneg _)
  have he (u : ℂ) (hu : ‖u‖=1) : ‖fderiv ℝ (χ hη a) x (Pi.single j u)‖ ≤ B := by
    exact ((fderiv ℝ (χ hη a) x).le_opNorm _).trans (by simpa [Pi.norm_single,hu] using hd)
  unfold dx dbarCoord
  rw [norm_div]
  have hn := norm_add_le (fderiv ℝ (χ hη a) x (Pi.single j 1)) (I * fderiv ℝ (χ hη a) x (Pi.single j I))
  rw [norm_mul,Complex.norm_I,one_mul] at hn
  norm_num
  linarith [he 1 norm_one,he I Complex.norm_I]

def active (η : ℝ) (x : Space d) : Finset (Index d) := LatticePartition.active d η (physical x)

theorem χ_sum_local (hη : 0 < η) (x : Space d) :
    (fun y => ∑ a ∈ active η x, χ hη a y) =ᶠ[𝓝 x] fun _ => 1 := by
  have he := (LatticePartition.denom_local hη (physical x)).comp_tendsto (chart d).continuous.continuousAt
  filter_upwards [he] with y hy
  change (∑ a ∈ active η x, ((LatticePartition.weight hη a (physical y):ℝ):ℂ)) = 1
  rw [← Complex.ofReal_sum]
  change ((∑ a ∈ active η x, LatticePartition.bump hη a (physical y)/LatticePartition.denom d hη (physical y):ℝ):ℂ) = _
  rw [← Finset.sum_div,← show LatticePartition.denom d hη (physical y) =
      ∑ a ∈ active η x, LatticePartition.bump hη a (physical y) from hy]
  simp [ne_of_gt (zero_lt_one.trans_le (LatticePartition.one_le_denom hη (physical y)))]

theorem dx_sum (hη : 0 < η) (x : Space d) (j : Fin d) :
    ∑ a ∈ active η x, dx hη a j x = 0 := by
  have h := (χ_sum_local hη x).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_sum (fun a _ => (smooth hη a).differentiable (by simp) x),fderiv_const_apply] at h
  have h1 := DFunLike.congr_fun h (Pi.single j (1:ℂ))
  have h2 := DFunLike.congr_fun h (Pi.single j I)
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.zero_apply] at h1 h2
  simp only [dx,dbarCoord,← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,h1,h2,mul_zero,add_zero,zero_div]

end AD470.CechFormsWeights
