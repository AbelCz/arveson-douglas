import AD470.CauchyLeftIdentity
import AD470.PolarFundamental
import Mathlib.Topology.UrysohnsLemma

/-! The raw weighted Cauchy transform tested against compactly supported functions,
    with both integrations taken in normalized planar area. -/
noncomputable section
open Complex MeasureTheory
open scoped ComplexConjugate ENNReal

namespace AD470.CauchyRightIdentity
open GaussianKernelBounds PolarDerivatives

/-- The integral with its original weight and its unmodified complex denominator. -/
def cauchy (f : ℂ → ℂ) (z : ℂ) : ℂ := ∫ w, rawC z w * f w ∂area

private theorem half_pos (z : ℂ) : 0 < half z := Real.exp_pos _
private theorem half_le (z : ℂ) : half z ≤ 1 := by
  unfold half
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)

theorem norm_rawC (z w : ℂ) :
    ‖rawC z w‖ = GaussianKernelBounds.radial (-1) 0 (z-w) * half w / half z := by
  have h := C_profile 0 z w
  simp only [pow_zero,one_mul,normalized,norm_mul,norm_div,Complex.norm_real,
    Real.norm_of_nonneg (half_pos _).le] at h
  exact (eq_div_iff (half_pos z).ne').mpr (by simpa [mul_comm] using (div_eq_iff (half_pos w).ne').mp h)

theorem measurable_rawC : Measurable (Function.uncurry rawC) := by
  unfold Function.uncurry rawC rawP
  have hc : Measurable (fun x : ℂ × ℂ => conj x.2) := Complex.continuous_conj.measurable.comp measurable_snd
  fun_prop

private theorem row_radial (z : ℂ) :
    Integrable (fun w => GaussianKernelBounds.radial (-1) 0 (z-w)) area ∧
    (∫ w, GaussianKernelBounds.radial (-1) 0 (z-w) ∂area) = mass 0 (-1) := by
  have h := radial_mass 0 (q := -1) (by norm_num)
  constructor
  · unfold area at h ⊢
    have hc : ENNReal.ofReal (Real.pi⁻¹) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr Real.pi_pos)
    rw [integrable_smul_measure hc ENNReal.ofReal_ne_top,integrable_comp_sub_left]
    exact (integrable_smul_measure hc ENNReal.ofReal_ne_top).mp h.1
  · rw [← h.2]
    simp only [area,integral_smul_measure,integral_sub_left_eq_self]

/-- The inner Bochner integral exists at every output point. -/
theorem input_integrable (f : ℂ → ℂ) (hf : Continuous f) (hc : HasCompactSupport f) (z : ℂ) :
    Integrable (fun w => rawC z w * f w) area := by
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hf
  apply ((row_radial z).1.mul_const (B / half z)).mono'
    (((measurable_rawC.comp (measurable_const.prodMk measurable_id)).mul hf.measurable).aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro w
  change ‖rawC z w * f w‖ ≤ _
  rw [norm_mul,norm_rawC]
  have h := (mul_le_of_le_one_left (norm_nonneg (f w)) (half_le w)).trans (hB w)
  calc
    _ = GaussianKernelBounds.radial (-1) 0 (z-w) * ((half w * ‖f w‖) / half z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h (half_pos z).le)
      (radial_nonneg _ _ _)

/-- Absolute integrability on the product justifies transposition even on the
    diagonal of the Cauchy kernel. -/
theorem joint_integrable (f g : ℂ → ℂ) (hf : Continuous f) (hc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    Integrable (Function.uncurry (fun z w => rawC z w * f w * g z)) (area.prod area) := by
  haveI : SFinite area := by unfold area; infer_instance
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hf
  have hB0 : 0 ≤ B := (norm_nonneg (f 0)).trans (hB 0)
  let t (z : ℂ) := ‖g z‖ / half z
  have ht (z : ℂ) : 0 ≤ t z := div_nonneg (norm_nonneg _) (half_pos z).le
  have htc : Continuous t := hg.norm.div (by unfold half; fun_prop) (fun z => (half_pos z).ne')
  have hts : HasCompactSupport t := by
    simp only [t,div_eq_mul_inv]
    exact hgc.norm.mul_right
  have hti : Integrable t area := (htc.integrable_of_hasCompactSupport (μ := volume) hts).smul_measure
    ENNReal.ofReal_ne_top
  let M (p : ℂ × ℂ) := (B * t p.1) * GaussianKernelBounds.radial (-1) 0 (p.1-p.2)
  have hM0 (z w : ℂ) : 0 ≤ M (z,w) := mul_nonneg (mul_nonneg hB0 (ht z)) (radial_nonneg ..)
  have hMm : Measurable M := (measurable_const.mul (htc.measurable.comp measurable_fst)).mul
    ((measurable_radial _ _).comp (measurable_fst.sub measurable_snd))
  have hM : Integrable M (area.prod area) := by
    apply (integrable_prod_iff hMm.aestronglyMeasurable).mpr
    constructor
    · exact Filter.Eventually.of_forall fun z => (row_radial z).1.const_mul (B*t z)
    · convert (hti.const_mul B).mul_const (mass 0 (-1)) using 1
      funext z
      simp only [Real.norm_of_nonneg (hM0 _ _), M,integral_const_mul,(row_radial _).2]
  apply hM.mono'
    (((measurable_rawC.mul (hf.measurable.comp measurable_snd)).mul
      (hg.measurable.comp measurable_fst)).aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  rintro ⟨z,w⟩
  dsimp only [Function.uncurry_apply_pair, M]
  simp only [norm_mul,norm_rawC]
  have h := (mul_le_of_le_one_left (norm_nonneg (f w)) (half_le w)).trans (hB w)
  calc
    _ = (half w * ‖f w‖ * t z) * GaussianKernelBounds.radial (-1) 0 (z-w) := by dsimp [t]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (ht z)) (radial_nonneg ..)

theorem transpose (f g : ℂ → ℂ) (hf : Continuous f) (hc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    (∫ z, cauchy f z * g z ∂area) = ∫ w, ∫ z, rawC z w * f w * g z ∂area ∂area := by
  haveI : SFinite area := by unfold area; infer_instance
  simpa only [cauchy,integral_mul_const] using integral_integral_swap (joint_integrable f g hf hc hg hgc)

private theorem derivative_kernel (w : ℂ) (φ : ℂ → ℂ) (hφ : ContDiff ℝ 1 φ) (z : ℂ) :
    dbar (fun v => rawP v w * φ v) z = rawP z w * dbar φ z := by
  rw [CauchyLeftIdentity.dbar_mul _ _ _ ((CauchyLeftIdentity.rawP_first_contDiff w).differentiable le_rfl z)
    (hφ.differentiable le_rfl z),CauchyLeftIdentity.dbar_rawP_first,zero_mul,zero_add]

theorem column_identity (w : ℂ) (φ : ℂ → ℂ) (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (v : ℂ) :
    (∫ z, rawC z w * v * dbar φ z ∂area) = -(v * φ w) := by
  have hId := PolarFundamental.centered (fun z => rawP z w * φ z)
    ((CauchyLeftIdentity.rawP_first_contDiff w).mul hφ) hφc.mul_left w
  calc
    _ = v * ∫ z, dbar (fun u => rawP u w * φ u) z / (z-w) ∂area := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro z
      dsimp only
      rw [derivative_kernel w φ hφ z,rawC]
      ring
    _ = _ := by
      rw [area,integral_smul_measure,ENNReal.toReal_ofReal (by positivity), hId,
        CauchyLeftIdentity.weighted_diagonal,one_mul]
      simp only [Complex.real_smul,Complex.ofReal_inv]
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
      ring

/-- Each compactly supported continuous test has an integrable pairing with the transform. -/
theorem pairing_integrable (f g : ℂ → ℂ) (hf : Continuous f) (hc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    Integrable (fun z => cauchy f z * g z) area := by
  haveI : SFinite area := by unfold area; infer_instance
  have h := (joint_integrable f g hf hc hg hgc).integral_prod_left
  simpa only [cauchy,Function.uncurry_apply_pair,integral_mul_const] using h

theorem rawC_cancel_ae (z : ℂ) : ∀ᵐ w ∂area, rawC z w * (z-w) = rawP z w := by
  filter_upwards [diagonal_null z] with w hw
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr hw)

/-- The actual integral represents a regular distribution for ordinary compactly supported input. -/
theorem locallyIntegrable_cauchy (f : ℂ → ℂ) (hf : Continuous f) (hc : HasCompactSupport f) :
    LocallyIntegrable (cauchy f) area := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  obtain ⟨g,hgK,_,hgc,_⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty (Set.disjoint_empty K)
  have h := pairing_integrable f (fun z => (g z : ℂ)) hf hc
    (Complex.continuous_ofReal.comp g.continuous) (hgc.comp_left (g := Complex.ofReal) Complex.ofReal_zero)
  apply h.integrableOn.congr_fun _ hK.measurableSet
  intro z hz
  have he : g z = 1 := hgK hz
  simp only [he,Complex.ofReal_one,mul_one]

/-- The distributional identity ∂̄(C f) = f with normalized planar area. -/
theorem weak_right_inverse (f φ : ℂ → ℂ) (hf : Continuous f) (hc : HasCompactSupport f)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    (∫ z, cauchy f z * dbar φ z ∂area) = -(∫ w, f w * φ w ∂area) := by
  rw [transpose f _ hf hc (continuous_dbar φ hφ) (PolarFundamental.compact_dbar hφc)]
  simp_rw [column_identity _ φ hφ hφc _,integral_neg]

end AD470.CauchyRightIdentity
