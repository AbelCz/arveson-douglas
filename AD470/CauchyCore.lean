import AD470.ConjugatedCauchy
import AD470.GraphCore
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Compact approximants for extending the conjugated differential identities
to bounded regular inputs, in particular to slices of Schwartz half-densities. -/
noncomputable section
open MeasureTheory Filter Complex Set
open scoped Topology ContDiff
namespace AD470.CauchyCore
open GaussianKernelBounds ConjugatedCauchy PolarDerivatives CauchyLeftIdentity

private def embed : ℂ ≃L[ℝ] (Fin 1 → ℂ) := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℂ).symm
def χ (m : ℕ) (z : ℂ) := GraphCore.cutoff m (embed z)
theorem χ_smooth (m : ℕ) : ContDiff ℝ ∞ (χ m) := (GraphCore.cutoff_diff m).comp embed.contDiff
theorem χ_compact (m : ℕ) : HasCompactSupport (χ m) := (GraphCore.cutoff_compact m).comp_homeomorph embed.toHomeomorph
theorem χ_bound (m : ℕ) (z : ℂ) : ‖χ m z‖ ≤ 1 := GraphCore.cutoff_norm m _
theorem χ_limit (z : ℂ) : Tendsto (fun m => χ m z) atTop (𝓝 1) := GraphCore.cutoff_limit _

private theorem dbar_χ (m : ℕ) (z : ℂ) :
    dbar (χ m) z = WeakDolbeault.dbarCoord 0 (GraphCore.cutoff m) (embed z) := by
  have h := ((GraphCore.cutoff_diff m).differentiable (by simp) (embed z)).hasFDerivAt.comp z embed.hasFDerivAt
  have he (w : ℂ) : embed w = Pi.single 0 w := by
    funext i
    rw [Subsingleton.elim i 0,Pi.single_eq_same]
    rfl
  change ((fderiv ℝ (GraphCore.cutoff m ∘ embed) z) 1 + I*(fderiv ℝ (GraphCore.cutoff m ∘ embed) z) I)/2 = _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,he,WeakDolbeault.dbarCoord]

theorem χ_derivatives : ∃ B : ℝ, 0 ≤ B ∧ (∀ m z, ‖dbar (χ m) z‖ ≤ B) ∧
    (∀ z, Tendsto (fun m => dbar (χ m) z) atTop (𝓝 0)) := by
  obtain ⟨B,hB,h⟩ := GraphCore.cutoff_partial_bound (0 : Fin 1)
  have hb m z : ‖dbar (χ m) z‖ ≤ GraphCore.scale m * B := by rw [dbar_χ]; exact h _ _
  refine ⟨B,hB,fun m z => (hb m z).trans (mul_le_of_le_one_left hB ?_),?_⟩
  · unfold GraphCore.scale
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg m (α := ℝ)]) (by positivity)
  · intro z
    apply squeeze_zero_norm (fun m => hb m z)
    simpa only [zero_mul] using GraphCore.scale_limit.mul_const B

theorem row_mass (K : Kind) (z : ℂ) :
    Integrable (fun w => ‖K.kernel z w‖) area ∧ (∫ w, ‖K.kernel z w‖ ∂area) = mass 0 K.q := by
  have hp (w : ℂ) : ‖K.kernel z w‖ = radial K.q 0 (z-w) := by simpa using K.profile 0 z w
  have hq : -2 < K.q := by cases K <;> norm_num [Kind.q]
  have he : (∫ w, ‖K.kernel z w‖ ∂area) = mass 0 K.q := by
    simp_rw [hp]
    rw [← (radial_mass 0 hq).2]
    simp only [area,integral_smul_measure,integral_sub_left_eq_self]
  refine ⟨?_,he⟩
  by_contra hi
  rw [integral_undef hi] at he
  cases K <;> simp [Kind.q,mass_P_zero,mass_C_zero,Real.pi_pos.ne'] at he
  exact (Real.sqrt_pos.mpr Real.pi_pos).ne' he

theorem op_bound (K : Kind) (f : ℂ → ℂ) (B : ℝ) (hB : ∀ w, ‖f w‖ ≤ B) (z : ℂ) :
    ‖op K f z‖ ≤ mass 0 K.q * B := by
  calc
    _ ≤ ∫ w, ‖K.kernel z w‖ * B ∂area :=
      norm_integral_le_of_norm_le ((row_mass K z).1.mul_const _) (Eventually.of_forall fun w =>
        (norm_mul ..).le.trans (mul_le_mul_of_nonneg_left (hB w) (norm_nonneg _)))
    _ = _ := by rw [integral_mul_const,(row_mass K z).2]

theorem op_tendsto (K : Kind) (f : ℕ → ℂ → ℂ) (g : ℂ → ℂ) (B : ℝ)
    (hf : ∀ m, Measurable (f m)) (hB : ∀ m w, ‖f m w‖ ≤ B)
    (hlim : ∀ w, Tendsto (fun m => f m w) atTop (𝓝 (g w))) (z : ℂ) :
    Tendsto (fun m => op K (f m) z) atTop (𝓝 (op K g z)) :=
  tendsto_integral_of_dominated_convergence (fun w => ‖K.kernel z w‖ * B)
    (fun m => ((K.measurable_kernel.comp (measurable_const.prodMk measurable_id)).mul (hf m)).aestronglyMeasurable)
    ((row_mass K z).1.mul_const _) (fun m => Eventually.of_forall fun w =>
      (norm_mul ..).le.trans (mul_le_mul_of_nonneg_left (hB m w) (norm_nonneg _)))
    (Eventually.of_forall fun w => (hlim w).const_mul _)

def trunc (m : ℕ) (f : ℂ → ℂ) (z : ℂ) := χ m z * f z

theorem trunc_deriv (m : ℕ) (f : ℂ → ℂ) (hf : ContDiff ℝ 1 f) (z : ℂ) :
    derivative (trunc m f) z = dbar (χ m) z * f z + χ m z * derivative f z := by
  unfold derivative trunc
  rw [dbar_mul _ _ _ ((χ_smooth m).differentiable (by simp) _) (hf.differentiable le_rfl _)]
  ring

theorem left_bounded (f : ℂ → ℂ) (hf : ContDiff ℝ 1 f) (A B : ℝ)
    (ha : ∀ z, ‖f z‖ ≤ A) (hb : ∀ z, ‖derivative f z‖ ≤ B) (z : ℂ) :
    op .cauchyGreen (derivative f) z = f z - op .bargmann f z := by
  obtain ⟨M,hM,hm,ht⟩ := χ_derivatives
  have hd : Continuous (derivative f) :=
    (continuous_dbar f hf).add ((continuous_id.div_const 2).mul hf.continuous)
  have hx m : ContDiff ℝ 1 (trunc m f) := ((χ_smooth m).of_le (by simp)).mul hf
  have hs m : HasCompactSupport (trunc m f) := (χ_compact m).mul_right
  have hc m := left_identity _ (hx m) (hs m) z
  have hχ w : Tendsto (fun m => trunc m f w) atTop (𝓝 (f w)) := by
    simpa only [trunc,one_mul] using (χ_limit w).mul_const (f w)
  have hnorm m w : ‖trunc m f w‖ ≤ A := by
    rw [trunc,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ_bound m w)).trans (ha w)
  have hdlim w : Tendsto (fun m => derivative (trunc m f) w) atTop (𝓝 (derivative f w)) := by
    simp_rw [trunc_deriv _ _ hf]
    simpa only [zero_mul,one_mul,zero_add] using ((ht w).mul_const (f w)).add ((χ_limit w).mul_const (derivative f w))
  have hder m : Continuous (derivative (trunc m f)) :=
    (continuous_dbar _ (hx m)).add ((continuous_id.div_const 2).mul (hx m).continuous)
  have hbound m w : ‖derivative (trunc m f) w‖ ≤ M*A+B := by
    rw [trunc_deriv _ _ hf]
    apply (norm_add_le _ _).trans
    simp only [norm_mul]
    exact add_le_add (mul_le_mul (hm m w) (ha w) (norm_nonneg _) hM)
      ((mul_le_of_le_one_left (norm_nonneg _) (χ_bound m w)).trans (hb w))
  have h₁ := op_tendsto .cauchyGreen _ _ _ (fun m => (hder m).measurable) hbound hdlim z
  have h₂ := op_tendsto .bargmann _ _ _ (fun m => (hx m).continuous.measurable) hnorm hχ z
  exact tendsto_nhds_unique h₁ ((hχ z).sub h₂ |>.congr (fun m => (hc m).symm))

private theorem compact_integrable {g : ℂ → ℂ} (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable g area := (hg.integrable_of_hasCompactSupport (μ := volume) hc).smul_measure ENNReal.ofReal_ne_top

theorem measurable_op (K : Kind) (f : ℂ → ℂ) (hf : Measurable f) : Measurable (op K f) := by
  letI : SFinite area := by unfold area; infer_instance
  exact (K.measurable_kernel.mul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right.measurable

private theorem pair_limit (f : ℕ → ℂ → ℂ) (g h : ℂ → ℂ) (B : ℝ) (hh : Integrable h area)
    (hf : ∀ m, Measurable (f m)) (hb : ∀ m z, ‖f m z‖ ≤ B)
    (ht : ∀ z, Tendsto (fun m => f m z) atTop (𝓝 (g z))) :
    Tendsto (fun m => ∫ z, f m z * h z ∂area) atTop (𝓝 (∫ z, g z * h z ∂area)) :=
  tendsto_integral_of_dominated_convergence (fun z => B * ‖h z‖)
    (fun m => (hf m).aestronglyMeasurable.mul hh.1) (hh.norm.const_mul B)
    (fun m => Eventually.of_forall fun z => (norm_mul ..).le.trans (mul_le_mul_of_nonneg_right (hb m z) (norm_nonneg _)))
    (Eventually.of_forall fun z => (ht z).mul_const _)

private theorem test_regular (φ : ℂ → ℂ) (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    Continuous (testDerivative φ) ∧ HasCompactSupport (testDerivative φ) :=
  ⟨(continuous_dbar _ hφ).sub ((continuous_id.div_const 2).mul hφ.continuous),
    by
      let v (z : ℂ) := -(z/2)*φ z
      have hv : HasCompactSupport v := hs.mul_left (f := fun z => -(z/2))
      have he : testDerivative φ = dbar φ + v := by
        funext z
        simp only [testDerivative,Pi.add_apply,v,neg_mul,sub_eq_add_neg]
      rw [he]
      exact (PolarFundamental.compact_dbar hs).add hv⟩

theorem weak_right_bounded (f : ℂ → ℂ) (hf : Continuous f) (A : ℝ) (ha : ∀ z, ‖f z‖ ≤ A)
    (φ : ℂ → ℂ) (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    (∫ z, op .cauchyGreen f z * testDerivative φ z ∂area) = -(∫ z, f z * φ z ∂area) := by
  have hx m : Continuous (trunc m f) := (χ_smooth m).continuous.mul hf
  have h₀ m := weak_right_identity (trunc m f) φ (hx m) (χ_compact m).mul_right hφ hs
  have ht z : Tendsto (fun m => trunc m f z) atTop (𝓝 (f z)) := by
    simpa only [trunc,one_mul] using (χ_limit z).mul_const (f z)
  have hb m z : ‖trunc m f z‖ ≤ A :=
    (norm_mul ..).le.trans ((mul_le_of_le_one_left (norm_nonneg _) (χ_bound m z)).trans (ha z))
  have hop z := op_tendsto .cauchyGreen _ _ A (fun m => (hx m).measurable) hb ht z
  obtain ⟨hd,hc⟩ := test_regular φ hφ hs
  have hL := pair_limit _ _ _ _ (compact_integrable hd hc)
    (fun m => measurable_op .cauchyGreen _ (hx m).measurable)
    (fun m => op_bound .cauchyGreen _ A (hb m)) hop
  have hR := pair_limit _ _ _ _ (compact_integrable hφ.continuous hs) (fun m => (hx m).measurable) hb ht
  exact tendsto_nhds_unique hL (hR.neg.congr (fun m => (h₀ m).symm))

theorem mean_dbar_zero (g : ℂ → ℂ) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    (∫ z, dbar g z ∂area) = 0 := by
  let G (z : ℂ) := z*g z
  have hd z : dbar G z = z*dbar g z := by
    change dbar (fun w => id w*g w) z = _
    rw [dbar_mul id g z differentiableAt_id (hg.differentiable le_rfl _),
      dbar_of_holomorphic id z differentiableAt_id,zero_mul,zero_add,id_eq]
  have he : (fun z => dbar G z/z) =ᵐ[volume] dbar g := by
    filter_upwards [show ∀ᵐ z : ℂ ∂volume, z ≠ 0 from by simp [ae_iff]] with z hz
    rw [hd,mul_div_cancel_left₀ _ hz]
  have hi := PolarFundamental.origin G (contDiff_id.mul hg) hc.mul_left
  rw [integral_congr_ae he] at hi
  rw [area,integral_smul_measure,hi]
  simp [G]

theorem parts (g φ : ℂ → ℂ) (hg : ContDiff ℝ 1 g) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∫ z, derivative g z * φ z ∂area) + (∫ z, g z * testDerivative φ z ∂area) = 0 := by
  obtain ⟨hcont,hs⟩ := test_regular φ hφ hc
  have hc₁ : Continuous (derivative g) := (continuous_dbar _ hg).add ((continuous_id.div_const 2).mul hg.continuous)
  have h₁ : Integrable (fun z => derivative g z * φ z) area := compact_integrable (hc₁.mul hφ.continuous) hc.mul_left
  have h₂ : Integrable (fun z => g z * testDerivative φ z) area := compact_integrable (hg.continuous.mul hcont) hs.mul_left
  rw [← integral_add h₁ h₂]
  apply Eq.trans _ (mean_dbar_zero _ (hg.mul hφ) hc.mul_left)
  apply integral_congr_ae
  filter_upwards [] with z
  rw [dbar_mul _ _ _ (hg.differentiable le_rfl _) (hφ.differentiable le_rfl _)]
  unfold derivative testDerivative
  ring

/-- A regular output with the weak identity has the claimed derivative
pointwise. The Schwartz mapping theorem provides this regularity on its core. -/
theorem right_bounded (f : ℂ → ℂ) (hf : ContDiff ℝ 1 f) (A : ℝ) (ha : ∀ z, ‖f z‖ ≤ A)
    (hT : ContDiff ℝ 1 (op .cauchyGreen f)) (z : ℂ) : derivative (op .cauchyGreen f) z = f z := by
  let u := op .cauchyGreen f
  have hd : Continuous (derivative u) :=
    (continuous_dbar u hT).add ((continuous_id.div_const 2).mul hT.continuous)
  have hpair (φ : ℂ → ℂ) (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
      (∫ w, derivative u w * φ w ∂area) = ∫ w, f w * φ w ∂area := by
    have h := parts u φ hT hφ hs
    rw [show (∫ w, u w * testDerivative φ w ∂area) = _ from weak_right_bounded _ hf.continuous A ha φ hφ hs] at h
    exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h)
  have htest (g : ℂ → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
      (∫ w, g w • derivative u w ∂volume) = ∫ w, g w • f w ∂volume := by
    let φ (w : ℂ) := (g w : ℂ)
    have h := hpair φ ((Complex.ofRealCLM.contDiff.comp hg).of_le (by simp))
      (hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero)
    simp only [area,integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le),Complex.real_smul] at h
    have hn : ((Real.pi⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_ne_zero Real.pi_ne_zero)
    have h' := mul_left_cancel₀ hn h
    simpa only [Complex.real_smul,φ,mul_comm] using h'
  have he := ae_eq_of_integral_contDiff_smul_eq hd.locallyIntegrable hf.continuous.locallyIntegrable htest
  exact congrFun (Measure.eq_of_ae_eq he hd hf.continuous) z

end AD470.CauchyCore
