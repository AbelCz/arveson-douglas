import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Group.Integral

/-! Scalar Gaussian kernels after conjugation by the half-density.
    Area is normalized by π throughout. -/

noncomputable section
open MeasureTheory Complex
open scoped ENNReal ComplexConjugate
namespace AD470.GaussianKernelBounds

def area : Measure ℂ := ENNReal.ofReal (Real.pi⁻¹) • volume

def half (z : ℂ) : ℝ := Real.exp (-‖z‖^2/2)

def rawP (z w : ℂ) : ℂ := Complex.exp (z * conj w - (‖w‖^2 : ℝ))

def rawC (z w : ℂ) : ℂ := rawP z w / (z-w)

def normalized (K : ℂ → ℂ → ℂ) (z w : ℂ) : ℂ := (half z : ℂ) * K z w / (half w : ℂ)

theorem normalizedP_norm (z w : ℂ) : ‖normalized rawP z w‖ = half (z-w) := by
  simp only [normalized, rawP, norm_div, norm_mul, Complex.norm_exp, Complex.norm_real,
    half, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.sub_re, Complex.ofReal_re]
  rw [← Real.exp_add, ← Real.exp_sub]
  congr 1
  rw [Complex.sq_norm (z-w), Complex.normSq_sub]
  simp only [Complex.normSq_eq_norm_sq]
  ring

theorem normalizedC_norm (z w : ℂ) : ‖normalized rawC z w‖ = half (z-w) / ‖z-w‖ := by
  rw [← normalizedP_norm]
  unfold normalized rawC
  rw [norm_div, norm_mul, norm_div, norm_div, norm_mul]
  ring

theorem diagonal_null (z : ℂ) : ∀ᵐ w ∂area, z ≠ w := by
  apply Measure.ae_smul_measure (μ := volume)
  rw [ae_iff]
  simp [eq_comm (a := z)]

/-- A radial power times the polynomial translation allowance and the conjugated Gaussian. -/
def radial (q : ℝ) (L : ℕ) (u : ℂ) : ℝ := (1+‖u‖)^L * (‖u‖^q * half u)

/-- Exact normalized polar mass; the recursion multiplies the integrand by (1+r). -/
def mass : ℕ → ℝ → ℝ
  | 0, q => (1/2 : ℝ)^(-(q+2)/2) * Real.Gamma ((q+2)/2)
  | L+1, q => mass L q + mass L (q+1)

theorem radial_nonneg (q : ℝ) (L : ℕ) (u : ℂ) : 0 ≤ radial q L u := by
  unfold radial half
  positivity

theorem measurable_radial (q : ℝ) (L : ℕ) : Measurable (radial q L) := by
  unfold radial half
  fun_prop

private theorem radial_zero {q : ℝ} (hq : -2 < q) :
    Integrable (radial q 0) area ∧ (∫ u, radial q 0 u ∂area) = mass 0 q := by
  have h := Complex.integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=q) (b:=1/2)
    (by norm_num) hq (by norm_num)
  have he : (∫ u : ℂ, radial q 0 u) = Real.pi * mass 0 q := by
    simpa only [radial, half, pow_zero, one_mul, Real.rpow_two, show ∀ x : ℝ,
      -(1/2:ℝ)*x = -x/2 from fun x => by ring, mass,
      show 2*Real.pi/2 = Real.pi by ring, mul_assoc] using h
  have hpos : 0 < Real.pi * mass 0 q := by
    apply mul_pos Real.pi_pos
    unfold mass
    apply mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos (by linarith))
  have hint : Integrable (radial q 0) := by
    by_contra hn
    exact hpos.ne' (he.symm.trans (integral_undef hn))
  exact ⟨hint.smul_measure ENNReal.ofReal_ne_top, by
    rw [area, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, he,
      inv_mul_cancel_left₀ Real.pi_ne_zero]⟩

theorem radial_mass (L : ℕ) {q : ℝ} (hq : -2 < q) :
    Integrable (radial q L) area ∧ (∫ u, radial q L u ∂area) = mass L q := by
  induction L generalizing q with
  | zero => exact radial_zero hq
  | succ L ih =>
    obtain ⟨hi,hm⟩ := ih hq
    obtain ⟨hi',hm'⟩ := ih (show -2 < q+1 by linarith)
    have he : radial q (L+1) =ᵐ[area] fun u => radial q L u + radial (q+1) L u := by
      filter_upwards [diagonal_null 0] with u hu
      have hp : 0 < ‖u‖ := norm_pos_iff.mpr hu.symm
      simp only [radial, pow_succ, Real.rpow_add hp, Real.rpow_one]
      ring
    exact ⟨(hi.add hi').congr he.symm, by rw [integral_congr_ae he, integral_add hi hi', hm, hm', mass]⟩

theorem P_profile (L : ℕ) (z w : ℂ) :
    (1+‖z-w‖)^L * ‖normalized rawP z w‖ = radial 0 L (z-w) := by
  simp [radial, normalizedP_norm]

theorem C_profile (L : ℕ) (z w : ℂ) :
    (1+‖z-w‖)^L * ‖normalized rawC z w‖ = radial (-1) L (z-w) := by
  simp only [radial, normalizedC_norm, Real.rpow_neg_one]
  ring

private theorem measure_cauchy_sq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (g : X → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x, g x ∂μ)^2 ≤ (∫⁻ _, (1 : ℝ≥0∞) ∂μ) * ∫⁻ x, (g x)^2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun _ => 1) (g := g) aemeasurable_const hg.aemeasurable
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, ENNReal.rpow_two] at h
  convert pow_le_pow_left' h 2 using 1
  rw [mul_pow]
  simp only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- Schur's estimate in squared L² form for a scalar nonnegative kernel.
    The row and column integrals are independent conditions. -/
theorem schur_sq {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (K : X → X → ℝ≥0∞) (hk : Measurable (Function.uncurry K))
    (A B : ℝ≥0∞) (hr : ∀ z, ∫⁻ w, K z w ∂μ ≤ A) (hc : ∀ w, ∫⁻ z, K z w ∂μ ≤ B)
    (g : X → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z, (∫⁻ w, K z w * g w ∂μ)^2 ∂μ) ≤ (A*B) * ∫⁻ w, (g w)^2 ∂μ := by
  have hh (z : X) : (∫⁻ w, K z w * g w ∂μ)^2 ≤ A * ∫⁻ w, K z w * (g w)^2 ∂μ := by
    have hK : Measurable (K z) := hk.comp (measurable_const.prodMk measurable_id)
    have h := measure_cauchy_sq (μ.withDensity (K z)) g hg
    simp only [lintegral_withDensity_eq_lintegral_mul μ hK hg,
      lintegral_withDensity_eq_lintegral_mul μ hK measurable_const,
      lintegral_withDensity_eq_lintegral_mul μ hK (hg.pow_const 2), Pi.mul_apply, mul_one] at h
    exact h.trans (mul_le_mul_right' (hr z) _)
  let F (z w : X) := K z w * (g w)^2
  have hF : Measurable (Function.uncurry F) := hk.mul ((hg.comp measurable_snd).pow_const 2)
  calc
    _ ≤ ∫⁻ z, A * ∫⁻ w, F z w ∂μ ∂μ := lintegral_mono hh
    _ = A * ∫⁻ w, ∫⁻ z, F z w ∂μ ∂μ := by
      rw [lintegral_const_mul A hF.lintegral_prod_right, lintegral_lintegral_swap hF.aemeasurable]
    _ ≤ A * ∫⁻ w, B * (g w)^2 ∂μ := by
      apply mul_le_mul_left'
      apply lintegral_mono
      intro w
      unfold F
      have hm : Measurable (fun z => K z w) := hk.comp (measurable_id.prodMk measurable_const)
      change (∫⁻ z, K z w * (g w)^2 ∂μ) ≤ _
      rw [lintegral_mul_const _ hm]
      exact mul_le_mul_right' (hc w) _
    _ = _ := by rw [lintegral_const_mul B (hg.pow_const 2), mul_assoc]

/-- Both normalized radial profiles have a fixed L² bound, including
    the displacement factor (1+|z-w|)^L. -/
theorem radial_schur_sq {q : ℝ} (hq : -2 < q) (L : ℕ) (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z, (∫⁻ w, ENNReal.ofReal (radial q L (z-w)) * g w ∂area)^2 ∂area) ≤
      ENNReal.ofReal (mass L q)^2 * ∫⁻ w, (g w)^2 ∂area := by
  let W (u : ℂ) := ENNReal.ofReal (radial q L u)
  have hW : Measurable W := (measurable_radial q L).ennreal_ofReal
  have hmass : ∫⁻ u, W u ∂area = ENNReal.ofReal (mass L q) := by
    rw [← (radial_mass L hq).2]
    exact (ofReal_integral_eq_lintegral_ofReal (radial_mass L hq).1
      (Filter.Eventually.of_forall fun u => radial_nonneg q L u)).symm
  haveI : SFinite area := by unfold area; infer_instance
  have row (z : ℂ) : (∫⁻ w, W (z-w) ∂area) = ENNReal.ofReal (mass L q) := by
    rw [← hmass]
    simp only [area, lintegral_smul_measure, lintegral_sub_left_eq_self]
  have col (w : ℂ) : (∫⁻ z, W (z-w) ∂area) = ENNReal.ofReal (mass L q) := by
    rw [← hmass]
    simp only [area, lintegral_smul_measure, lintegral_sub_right_eq_self]
  simpa only [sq] using schur_sq area (fun z w => W (z-w)) (hW.comp (measurable_fst.sub measurable_snd))
    _ _ (fun z => (row z).le) (fun w => (col w).le) g hg

/-- An actual Bochner integral dominated by the translated radial kernel exists
    almost everywhere and obeys the squared L² estimate. -/
theorem radial_bochner {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {q : ℝ} (hq : -2 < q) (L : ℕ) (F : ℂ → ℂ → E)
    (hF : StronglyMeasurable (Function.uncurry F)) (g : ℂ → ℝ≥0∞)
    (hg : Measurable g) (h2 : (∫⁻ w, (g w)^2 ∂area) < ⊤)
    (hdom : ∀ z w, ‖F z w‖ₑ ≤ ENNReal.ofReal (radial q L (z-w)) * g w) :
    (∀ᵐ z ∂area, Integrable (F z) area) ∧
    MemLp (fun z => ∫ w, F z w ∂area) 2 area ∧
    (∫⁻ z, ‖∫ w, F z w ∂area‖ₑ^2 ∂area) ≤ ENNReal.ofReal (mass L q)^2 * ∫⁻ w, (g w)^2 ∂area := by
  let T (z : ℂ) := ∫⁻ w, ENNReal.ofReal (radial q L (z-w)) * g w ∂area
  haveI : SFinite area := by unfold area; infer_instance
  have ht : Measurable T :=
    (((measurable_radial q L).ennreal_ofReal.comp (measurable_fst.sub measurable_snd)).mul
      (hg.comp measurable_snd)).lintegral_prod_right'
  have hmaj := radial_schur_sq hq L g hg
  have hfin : (∫⁻ z, (T z)^2 ∂area) < ⊤ := hmaj.trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) h2)
  have hae := ae_lt_top (ht.pow_const 2) hfin.ne
  have hb (z : ℂ) : (∫⁻ w, ‖F z w‖ₑ ∂area) ≤ T z := lintegral_mono (hdom z)
  have he : (∫⁻ z, ‖∫ w, F z w ∂area‖ₑ^2 ∂area) ≤ (∫⁻ z, (T z)^2 ∂area) :=
    lintegral_mono fun z => pow_le_pow_left' ((enorm_integral_le_lintegral_enorm _).trans (hb z)) 2
  refine ⟨?_, ⟨hF.integral_prod_right.aestronglyMeasurable, ?_⟩, he.trans hmaj⟩
  · filter_upwards [hae] with z hz
    refine ⟨(hF.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable,
      hasFiniteIntegral_iff_enorm.mpr ((hb z).trans_lt ?_)⟩
    by_contra! h
    rw [top_le_iff.mp h, ENNReal.top_pow (by decide)] at hz
    exact lt_irrefl _ hz
  · apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)).mpr
    simpa using he.trans_lt hfin

inductive Kind
  | bargmann
  | cauchyGreen

def Kind.q : Kind → ℝ
  | .bargmann => 0
  | .cauchyGreen => -1

def Kind.kernel : Kind → ℂ → ℂ → ℂ
  | .bargmann => normalized rawP
  | .cauchyGreen => normalized rawC

theorem Kind.profile (K : Kind) (L : ℕ) (z w : ℂ) :
    (1+‖z-w‖)^L * ‖K.kernel z w‖ = radial K.q L (z-w) := by
  cases K
  · exact P_profile L z w
  · exact C_profile L z w

/-- Multiplication by J(z) identifies the moving norm at z with a fixed
    Banach norm. Only the relative change J(z) J(w)⁻¹ enters the bound. -/
theorem moving_kernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (K : Kind) (J : ℂ → E ≃L[ℂ] E) (L : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hJ : ∀ z w v, ‖J z ((J w).symm v)‖ ≤ C * (1+‖z-w‖)^L * ‖v‖)
    (f : ℂ → E) (hfm : Measurable (fun w => ‖f w‖ₑ)) (hf : MemLp f 2 area)
    (joint : StronglyMeasurable (Function.uncurry (fun z w => K.kernel z w • J z ((J w).symm (f w))))) :
    let F (z w : ℂ) := K.kernel z w • J z ((J w).symm (f w))
    (∀ᵐ z ∂area, Integrable (F z) area) ∧ MemLp (fun z => ∫ w, F z w ∂area) 2 area ∧
    (∫⁻ z, ‖∫ w, F z w ∂area‖ₑ^2 ∂area) ≤
      (ENNReal.ofReal C * ENNReal.ofReal (mass L K.q))^2 * ∫⁻ w, ‖f w‖ₑ^2 ∂area := by
  let g (w : ℂ) := ENNReal.ofReal C * ‖f w‖ₑ
  have hg : Measurable g := measurable_const.mul hfm
  have he : (∫⁻ w, (g w)^2 ∂area) = (ENNReal.ofReal C)^2 * ∫⁻ w, ‖f w‖ₑ^2 ∂area := by
    simp only [g, mul_pow, lintegral_const_mul _ (hfm.pow_const 2)]
  have hin : (∫⁻ w, ‖f w‖ₑ^2 ∂area) < ⊤ := by
    simpa using lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num) hf.2
  have h2 : (∫⁻ w, (g w)^2 ∂area) < ⊤ := he.trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hin)
  have hq : -2 < K.q := by cases K <;> norm_num [Kind.q]
  have hdom (z w : ℂ) : ‖K.kernel z w • J z ((J w).symm (f w))‖ₑ ≤
      ENNReal.ofReal (radial K.q L (z-w)) * g w := by
    have h := mul_le_mul_of_nonneg_left (hJ z w (f w)) (norm_nonneg (K.kernel z w))
    have h' : ‖K.kernel z w • J z ((J w).symm (f w))‖ ≤ radial K.q L (z-w) * (C * ‖f w‖) := by
      rw [norm_smul, ← K.profile]
      linarith only [h]
    simpa only [g, ENNReal.ofReal_mul (radial_nonneg _ _ _), ENNReal.ofReal_mul hC,
      ofReal_norm_eq_enorm] using ENNReal.ofReal_le_ofReal h'
  obtain ⟨habs,hmem,hest⟩ := radial_bochner hq L _ joint g hg h2 hdom
  refine ⟨habs,hmem,?_⟩
  rw [he] at hest
  simpa only [mul_pow, mul_assoc, mul_left_comm, mul_comm] using hest

theorem mass_P_zero : mass 0 0 = 2 := by norm_num [mass, Real.Gamma_one, Real.rpow_neg_one]

theorem mass_C_zero : mass 0 (-1) = Real.sqrt (2*Real.pi) := by
  rw [mass, show ((-1:ℝ)+2)/2 = 1/2 by norm_num, Real.Gamma_one_half_eq,
    show -((-1:ℝ)+2)/2 = -(1/2:ℝ) by norm_num,
    Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num)]
  rw [one_div, Real.sqrt_inv, inv_inv]

theorem Kind.measurable_kernel (K : Kind) : Measurable (Function.uncurry K.kernel) := by
  have h : Measurable (fun p : ℂ × ℂ => conj p.2) := Complex.continuous_conj.measurable.comp measurable_snd
  change Measurable (fun p : ℂ × ℂ => K.kernel p.1 p.2)
  cases K <;> dsimp only [Kind.kernel, normalized, rawC, rawP, half] <;> fun_prop

/-- Both scalar integral operators act on every scalar L² representative.
    The diagonal is assigned the usual totalized zero value for the Cauchy kernel. -/
theorem scalar_kernel (K : Kind) (f : ℂ → ℂ) (hf : MemLp f 2 area) :
    (∀ᵐ z ∂area, Integrable (fun w => K.kernel z w * f w) area) ∧
    MemLp (fun z => ∫ w, K.kernel z w * f w ∂area) 2 area ∧
    (∫⁻ z, ‖∫ w, K.kernel z w * f w ∂area‖ₑ^2 ∂area) ≤
      ENNReal.ofReal (mass 0 K.q)^2 * ∫⁻ w, ‖f w‖ₑ^2 ∂area := by
  let g := hf.1.mk f
  have hg : Measurable g := hf.1.stronglyMeasurable_mk.measurable
  have he : f =ᵐ[area] g := hf.1.ae_eq_mk
  have hrow (z : ℂ) : (fun w => K.kernel z w * f w) =ᵐ[area] (fun w => K.kernel z w * g w) :=
    he.mono fun w hw => congrArg _ hw
  have hfun : (fun z => ∫ w, K.kernel z w * f w ∂area) = fun z => ∫ w, K.kernel z w * g w ∂area :=
    funext fun z => integral_congr_ae (hrow z)
  have hnorm : (∫⁻ w, ‖f w‖ₑ^2 ∂area) = ∫⁻ w, ‖g w‖ₑ^2 ∂area :=
    lintegral_congr_ae (he.mono fun _ h => congrArg (fun v : ℂ => ‖v‖ₑ^2) h)
  have h := moving_kernel K (fun _ => ContinuousLinearEquiv.refl ℂ ℂ) 0 1 zero_le_one
    (fun z w v => by simp) g hg.enorm (hf.ae_eq he)
    ((K.measurable_kernel.mul (hg.comp measurable_snd)).stronglyMeasurable)
  change (∀ᵐ z ∂area, Integrable (fun w => K.kernel z w * g w) area) ∧
    MemLp (fun z => ∫ w, K.kernel z w * g w ∂area) 2 area ∧ _ at h
  refine ⟨h.1.mono (fun z hz => hz.congr (hrow z).symm), hfun ▸ h.2.1, ?_⟩
  change (∫⁻ z, ‖(fun z => ∫ w, K.kernel z w * f w ∂area) z‖ₑ^2 ∂area) ≤ _
  rw [hfun, hnorm]
  simpa only [ENNReal.ofReal_one, one_mul] using h.2.2

theorem eLpNorm_two_le_of_sq {E : Type*} [NormedAddCommGroup E] {f g : ℂ → E} {C : ℝ≥0∞}
    (hs : (∫⁻ z, ‖f z‖ₑ^2 ∂area) ≤ C^2 * ∫⁻ w, ‖g w‖ₑ^2 ∂area) :
    eLpNorm f 2 area ≤ C * eLpNorm g 2 area := by
  simp only [eLpNorm_eq_lintegral_rpow_enorm (show (2:ℝ≥0∞) ≠ 0 by norm_num)
    (show (2:ℝ≥0∞) ≠ ⊤ by norm_num), ENNReal.toReal_ofNat, ENNReal.rpow_two]
  apply (ENNReal.rpow_le_rpow hs (show 0 ≤ (1/2:ℝ) by norm_num)).trans_eq
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast C 2, ← ENNReal.rpow_mul]
  norm_num

theorem scalar_operator_bound (K : Kind) (f : ℂ → ℂ) (hf : MemLp f 2 area) :
    eLpNorm (fun z => ∫ w, K.kernel z w * f w ∂area) 2 area ≤
      ENNReal.ofReal (mass 0 K.q) * eLpNorm f 2 area :=
  eLpNorm_two_le_of_sq (scalar_kernel K f hf).2.2

end AD470.GaussianKernelBounds
