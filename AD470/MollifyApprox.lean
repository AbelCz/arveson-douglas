import AD470.DolbeaultMollify

/-! Strong L² convergence of normalized compact mollification on the actual
finite product of complex lines. -/
noncomputable section
open MeasureTheory Filter Complex ContinuousLinearMap
open scoped Topology ContDiff Convolution BigOperators Pointwise
namespace AD470.MollifyApprox
open WeakDolbeault GraphCore FixedComplex
attribute [local instance] DolbeaultMollify.flatHaar
variable {k : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def bump (k m : ℕ) : ContDiffBump (0 : Space k) :=
  ⟨scale m, 2 * scale m,scale_pos m,by linarith [scale_pos m]⟩

def avg (m : ℕ) (f : Space k → E) : Space k → E :=
  (bump k m).normed (ProductKernel.flat k) ⋆[lsmul ℝ ℝ, ProductKernel.flat k] f

theorem avg_ae (f : Space k → E) (hf : LocallyIntegrable f (ProductKernel.flat k)) :
    ∀ᵐ x ∂ProductKernel.flat k, Tendsto (fun m => avg m f x) atTop (𝓝 (f x)) := by
  apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) _ _ hf
  · simpa [bump] using scale_limit.const_mul 2
  · exact Eventually.of_forall fun _ => le_rfl

omit [CompleteSpace E] in
theorem avg_sq_le (m : ℕ) (f : Space k → E)
    (hf : Integrable f (ProductKernel.flat k))
    (hsq : Integrable (fun x => ‖f x‖^2) (ProductKernel.flat k)) (x : Space k) :
    ‖avg m f x‖^2 ≤ avg m (fun t => ‖f t‖^2) x := by
  let μ := ProductKernel.flat k
  let a := (bump k m).normed μ
  have ha (y) : 0 ≤ a y := (bump k m).nonneg_normed y
  have hai : Integrable a μ := (bump k m).integrable_normed
  have hal : (∫ y, a y ∂μ) = 1 := (bump k m).integral_normed
  let g (y : Space k) := ‖f (x-y)‖
  let R := ∫ y, a y * g y ∂μ
  have hR : 0 ≤ R := integral_nonneg fun y => mul_nonneg (ha y) (norm_nonneg _)
  have hi : Integrable (fun y => a y * g y) μ := (bump k m).hasCompactSupport_normed.convolutionExists_left
    (lsmul ℝ ℝ) (bump k m).continuous_normed hf.norm.locallyIntegrable x
  have hi2 : Integrable (fun y => a y * g y^2) μ := (bump k m).hasCompactSupport_normed.convolutionExists_left
    (lsmul ℝ ℝ) (bump k m).continuous_normed hsq.locallyIntegrable x
  have hl : ‖avg m f x‖ ≤ R := by
    apply norm_integral_le_of_norm_le hi
    exact Eventually.of_forall fun y => by
      change ‖a y • f (x-y)‖ ≤ a y * ‖f (x-y)‖
      rw [norm_smul,Real.norm_of_nonneg (ha y)]
  apply (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans
  have hz : 0 ≤ ∫ y, a y * g y^2 - (a y*g y)*(2*R) + a y*R^2 ∂μ := by
    apply integral_nonneg
    intro y
    change 0 ≤ a y * g y^2 - (a y*g y)*(2*R) + a y*R^2
    rw [show a y * g y^2 - (a y*g y)*(2*R) + a y*R^2 = a y*(g y-R)^2 by ring]
    exact mul_nonneg (ha y) (sq_nonneg _)
  rw [integral_add (f := fun y => a y*g y^2-(a y*g y)*(2*R)) (hi2.sub (hi.mul_const (2*R))) (hai.mul_const (R^2)),integral_sub hi2 (hi.mul_const (2*R)),
    integral_mul_const,integral_mul_const,hal,one_mul] at hz
  change R^2 ≤ ∫ y, a y * g y^2 ∂μ
  change 0 ≤ _ - R*(2*R) + R^2 at hz
  linarith

private theorem min_dominated {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u : ℕ → X → ℝ) (v : X → ℝ) (v0 : X → ℝ) (hm : ∀ n, AEStronglyMeasurable (u n) μ)
    (hv : Integrable v μ) (hp : ∀ n x, 0 ≤ u n x) (hv0 : ∀ x, 0 ≤ v x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => min (u n x) (v x)) atTop (𝓝 (v0 x))) :
    Tendsto (fun n => ∫ x, min (u n x) (v x) ∂μ) atTop (𝓝 (∫ x, v0 x ∂μ)) :=
  tendsto_integral_of_dominated_convergence v (fun n => ((hm n).aemeasurable.min hv.1.aemeasurable).aestronglyMeasurable) hv (fun n =>
    Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (le_min (hp n x) (hv0 x))]; exact min_le_right ..) hl

/-- Pointwise convergence and conservation of mass give L¹ convergence for
the nonnegative mollified squared norms. -/
private theorem mass_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u : ℕ → X → ℝ) (v : X → ℝ) (hu : ∀ n, Integrable (u n) μ)
    (hv : Integrable v μ) (hp : ∀ n x, 0 ≤ u n x) (hv0 : ∀ x, 0 ≤ v x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    (hMass : ∀ n, (∫ x, u n x ∂μ) = ∫ x, v x ∂μ) :
    Tendsto (fun n => ∫ x, |u n x-v x| ∂μ) atTop (𝓝 0) := by
  have hmin := min_dominated u v v (fun n => (hu n).1) hv hp hv0 (hl.mono fun x h => by simpa using h.min (tendsto_const_nhds (x := v x)))
  have hh (n : ℕ) : (∫ x, |u n x-v x| ∂μ) = (∫ x, v x ∂μ) + (∫ x, v x ∂μ) - 2 * ∫ x, min (u n x) (v x) ∂μ := by
    have hi : Integrable (fun x => min (u n x) (v x)) μ := hv.mono' (((hu n).1.aemeasurable.min hv.1.aemeasurable).aestronglyMeasurable)
      (Eventually.of_forall fun x => by simp only [Real.norm_of_nonneg (le_min (hp n x) (hv0 x)),min_le_right])
    simp_rw [show ∀ x, |u n x-v x| = u n x+v x-2*min (u n x) (v x) from fun x => by
      rcases le_total (u n x) (v x) with h|h
      · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring]
    rw [integral_sub (f := fun x => u n x+v x) ((hu n).add hv) (hi.const_mul 2),integral_add (hu n) hv,integral_const_mul,hMass]
  simp_rw [hh]
  convert tendsto_const_nhds.sub (hmin.const_mul 2) using 2
  ring

/-- Strong squared L² convergence for the fixed shrinking normalized bumps.
Both integrability hypotheses hold for compactly supported L² coefficients. -/
theorem avg_L2 (f : Space k → E) (hf : Integrable f (ProductKernel.flat k))
    (hs : Integrable (fun x => ‖f x‖^2) (ProductKernel.flat k)) :
    Tendsto (fun m => ∫ x, ‖avg m f x-f x‖^2 ∂ProductKernel.flat k) atTop (𝓝 0) := by
  let μ := ProductKernel.flat k
  let v (x : Space k) := ‖f x‖^2
  let u (m : ℕ) := avg m v
  let D (m : ℕ) (x : Space k) := ‖avg m f x-f x‖^2
  have hu (m : ℕ) : Integrable (u m) μ := (bump k m).integrable_normed.integrable_convolution (lsmul ℝ ℝ) hs
  have hp (m) (x : Space k) : 0 ≤ u m x := integral_nonneg fun y =>
    mul_nonneg ((bump k m).nonneg_normed y) (sq_nonneg _)
  have hMass (m) : (∫ x, u m x ∂μ) = ∫ x, v x ∂μ := by
    change (∫ x, ((bump k m).normed μ ⋆[lsmul ℝ ℝ,μ] v) x ∂μ) = _
    rw [integral_convolution _ (bump k m).integrable_normed hs,(bump k m).integral_normed]
    simp [v,μ]
  have hmass := mass_limit u v hu hs hp (fun _ => sq_nonneg _) (avg_ae v hs.locallyIntegrable) hMass
  have hmeas (m : ℕ) : AEStronglyMeasurable (D m) μ :=
    (((bump k m).integrable_normed.integrable_convolution (lsmul ℝ ℝ) hf).1.sub hf.1).norm.pow 2
  have limD : ∀ᵐ x ∂μ, Tendsto (fun m => D m x) atTop (𝓝 0) :=
    (avg_ae f hf.locallyIntegrable).mono fun x h => by simpa [D] using ((h.sub_const (f x)).norm.pow 2)
  have h4 := hs.const_mul 4
  have hmin := min_dominated D (fun x => 4*v x) (fun _ => 0) hmeas h4 (fun _ _ => sq_nonneg _)
    (fun _ => mul_nonneg (by norm_num) (sq_nonneg _)) (limD.mono fun x h => by
      simpa only [min_eq_left (show 0 ≤ 4*v x from mul_nonneg (by norm_num) (sq_nonneg _))]
        using h.min (tendsto_const_nhds (x := 4*v x)))
  have hb (m : ℕ) : (∫ x, D m x ∂μ) ≤
      (∫ x, min (D m x) (4*v x) ∂μ) + 2 * ∫ x, |u m x-v x| ∂μ := by
    have hmini : Integrable (fun x => min (D m x) (4*v x)) μ := h4.mono'
      (((hmeas m).aemeasurable.min h4.1.aemeasurable).aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        change ‖min (D m x) (4*v x)‖ ≤ 4*v x
        rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _)))]
        exact min_le_right ..)
    have habs : Integrable (fun x => |u m x - v x|) μ := ((hu m).sub hs).abs
    rw [← integral_const_mul,← integral_add hmini (habs.const_mul 2)]
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) (hmini.add (habs.const_mul 2))
    apply Eventually.of_forall
    intro x
    change D m x ≤ min (D m x) (4*v x) + 2*|u m x-v x|
    apply le_min_iff.mpr ?_ |>.trans_eq (min_add_add_right ..)
    constructor
    · linarith [abs_nonneg (u m x-v x)]
    · have hD := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (avg m f x) (f x)) 2
      have hJ := avg_sq_le m f hf hs x
      change ‖avg m f x‖^2 ≤ u m x at hJ
      change ‖avg m f x - f x‖^2 ≤ 4*‖f x‖^2 + 2*|u m x - v x|
      have hnv : v x = ‖f x‖^2 := rfl
      nlinarith [sq_nonneg (‖avg m f x‖-‖f x‖),le_abs_self (u m x-v x)]
  apply squeeze_zero (fun m => integral_nonneg fun x => sq_nonneg _) hb
  simpa using hmin.add (hmass.const_mul 2)

omit [CompleteSpace E] in
theorem avg_regular (f : Space k → E) (hf : LocallyIntegrable f (ProductKernel.flat k)) (m : ℕ) :
    ContDiff ℝ ∞ (avg m f) := (bump k m).hasCompactSupport_normed.contDiff_convolution_left
      (lsmul ℝ ℝ) (bump k m).contDiff_normed hf

omit [CompleteSpace E] in
theorem avg_compact (f : Space k → E) (hc : HasCompactSupport f) (m : ℕ) :
    HasCompactSupport (avg m f) := (bump k m).hasCompactSupport_normed.convolution _ hc

theorem avg_on_scalar (f : Space k → ℂ) (m : ℕ) :
    avg m f = DolbeaultMollify.smooth f (fun x => ((bump k m).normed (ProductKernel.flat k) x : ℂ)) := by
  funext x
  unfold avg
  rw [convolution_eq_swap,DolbeaultMollify.integral_formula]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by simp [Complex.real_smul,mul_comm]

theorem avg_row {f : Fin k → Space k → ℂ} {g : Space k → ℂ}
    (hf : ∀ j, LocallyIntegrable (f j) (ProductKernel.flat k))
    (h : WeakRow (ProductKernel.flat k) f g) (m : ℕ) (x : Space k) :
    (∑ j, dbarCoord j (avg m (f j)) x) = avg m g x := by
  simp_rw [avg_on_scalar]
  exact DolbeaultMollify.smooth_row hf h
    (Complex.ofRealCLM.contDiff.comp (bump k m).contDiff_normed)
    ((bump k m).hasCompactSupport_normed.comp_left (g := Complex.ofReal) Complex.ofReal_zero) x

omit [CompleteSpace E] in
/-- All mollifications with these shrinking bumps have supports in the same compact set. -/
theorem support_control (f : Space k → E) (hf : HasCompactSupport f) :
    ∃ K : Set (Space k), IsCompact K ∧ Function.support f ⊆ K ∧ ∀ m, Function.support (avg m f) ⊆ K := by
  let K := tsupport f + Metric.closedBall (0 : Space k) 2
  refine ⟨K,hf.isCompact.add (isCompact_closedBall ..),?_,?_⟩
  · intro x hx
    exact ⟨x,subset_tsupport f hx,0,Metric.mem_closedBall_self (by norm_num),add_zero x⟩
  · intro m
    apply (support_convolution_subset_swap (lsmul ℝ ℝ)).trans
    apply Set.add_subset_add (subset_tsupport f)
    rw [(bump k m).support_normed_eq]
    apply Metric.ball_subset_closedBall.trans
    apply Metric.closedBall_subset_closedBall
    change 2*scale m ≤ 2
    have hle : scale m ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
    linarith

/-- Compactly supported coefficients of finite moving energy admit these smooth
approximants in the actual weighted metric, uniformly across the mollifier index. -/
theorem avg_weighted {I : Ideal (Poly k)} {L n : ℕ} (f : Space k → Coeff I L n) (hm : Measurable f)
    (hc : HasCompactSupport f) (hs : Integrable (GraphCore.sq I L n f) (ProductKernel.flat k)) :
    Tendsto (fun m => ∫ x, GraphCore.sq I L n (fun x => avg m f x-f x) x ∂ProductKernel.flat k) atTop (𝓝 0) := by
  let μ := ProductKernel.flat k
  have hl := locallyIntegrable_of_energy I L n f hm hs
  have hf := (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).mp (hl.integrableOn_isCompact hc)
  have hf2 : Integrable (fun x => ‖f x‖^2) μ := by
    apply (integrableOn_iff_integrable_of_support_subset (s := tsupport f) ?_).mp
      ((memLp_compact I L n f hm hs (tsupport f) hc).integrable_norm_pow (by norm_num))
    intro x hx
    by_contra h
    exact hx (by simp [image_eq_zero_of_nmem_tsupport h])
  have hmem := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hf2
  obtain ⟨K,hK,hfK,hAK⟩ := support_control f hc
  obtain ⟨C,hC,hKsq⟩ := compact_comparison I L n K hK
  have hdom (m : ℕ) (x : Space k) :
      GraphCore.sq I L n (fun x => avg m f x-f x) x ≤ C^2 * ‖avg m f x-f x‖^2 := by
    by_cases hx : x ∈ K
    · simpa only [GraphCore.sq,mul_pow] using pow_le_pow_left₀ (size_nonneg I L n x _)
        (hKsq x hx (avg m f x-f x)).1 2
    · have hfx : f x = 0 := Function.nmem_support.mp (fun ht => hx (hfK ht))
      have hax : avg m f x = 0 := Function.nmem_support.mp (fun ht => hx (hAK m ht))
      have hzero : size I L n x 0 = 0 := by simpa using size_smul I L n x (0:ℂ) (0 : Coeff I L n)
      simp [GraphCore.sq,hfx,hax,hzero]
  have hb (m : ℕ) : (∫ x, GraphCore.sq I L n (fun x => avg m f x-f x) x ∂μ) ≤
      C^2 * ∫ x, ‖avg m f x-f x‖^2 ∂μ := by
    have ha : MemLp (avg m f) 2 μ := (avg_regular f hl m).continuous.memLp_of_hasCompactSupport (avg_compact f hc m)
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      (((ha.sub hmem).integrable_norm_pow (by norm_num)).const_mul (C^2)) (Eventually.of_forall (hdom m))
  apply squeeze_zero (fun m => integral_nonneg fun _ => sq_nonneg _) hb
  simpa [μ] using (avg_L2 f hf hf2).const_mul (C^2)

theorem avg_apply {s : ℕ} (f : Space k → Fin s → ℂ) (hf : LocallyIntegrable f (ProductKernel.flat k))
    (m : ℕ) (i : Fin s) (x : Space k) : avg m f x i = avg m (fun t => f t i) x := by
  let T : (Fin s → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj i
  have h := ((bump k m).hasCompactSupport_normed (μ := ProductKernel.flat k)).convolutionExists_left
    (lsmul ℝ ℝ) (bump k m).continuous_normed hf x
  exact (T.integral_comp_comm h).symm

/-- Graph-norm smoothing for a compactly supported weak row of actual fixed-complex
coefficients, with one common mollifier index for the input and its total derivative. -/
theorem compact_graph_row {I : Ideal (Poly k)} {L n : ℕ}
    (f : Fin k → Space k → Coeff I L n) (g : Space k → Coeff I L n)
    (hm : ∀ j, Measurable (f j)) (hmc : Measurable g)
    (hc : ∀ j, HasCompactSupport (f j)) (hgc : HasCompactSupport g)
    (he : ∀ j, Integrable (GraphCore.sq I L n (f j)) (ProductKernel.flat k))
    (hg : Integrable (GraphCore.sq I L n g) (ProductKernel.flat k))
    (hw : ∀ i, WeakRow (ProductKernel.flat k) (fun j x => f j x i) (fun x => g x i)) :
    (∀ m j, ContDiff ℝ ∞ (avg m (f j)) ∧ HasCompactSupport (avg m (f j))) ∧
    (∀ m x i, (∑ j, dbarCoord j (fun t => avg m (f j) t i) x) = avg m g x i) ∧
    (∀ j, Tendsto (fun m => ∫ x, GraphCore.sq I L n (fun x => avg m (f j) x-f j x) x ∂ProductKernel.flat k)
      atTop (𝓝 0)) ∧
    Tendsto (fun m => ∫ x, GraphCore.sq I L n (fun x => avg m g x-g x) x ∂ProductKernel.flat k)
      atTop (𝓝 0) := by
  have hloc (j) := locallyIntegrable_of_energy I L n (f j) (hm j) (he j)
  have hlocg := locallyIntegrable_of_energy I L n g hmc hg
  refine ⟨fun m j => ⟨avg_regular _ (hloc j) _,avg_compact _ (hc j) _⟩,?_,
    fun j => avg_weighted (f j) (hm j) (hc j) (he j),avg_weighted g hmc hgc hg⟩
  intro m x i
  simp_rw [avg_apply _ (hloc _) _ _ _,avg_apply _ hlocg _ _ _]
  apply avg_row _ (hw i)
  intro j
  let T : Coeff I L n →L[ℝ] ℂ := ContinuousLinearMap.proj i
  exact fun z => ((hloc j) z).imp fun K hK => ⟨hK.1,T.integrable_comp hK.2⟩

end AD470.MollifyApprox
