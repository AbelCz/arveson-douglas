import AD470.GaussianKernelBounds
import AD470.PolarFundamental
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
/-! The compact-data Cauchy–Green identity obtained by differentiating the Gaussian exponential. -/

noncomputable section
open Complex MeasureTheory
open scoped ComplexConjugate ENNReal
namespace AD470.CauchyLeftIdentity
open GaussianKernelBounds PolarDerivatives

theorem rawP_form (z w : ℂ) : rawP z w = Complex.exp ((z-w) * conj w) := by
  rw [rawP, sub_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem rawP_contDiff (z : ℂ) : ContDiff ℝ 1 (rawP z) := by
  have he : rawP z = fun w => Complex.exp ((z-w)*conj w) := funext (rawP_form z)
  rw [he]
  exact ((contDiff_const.sub contDiff_id).mul Complex.conjCLE.contDiff).cexp

theorem dbar_mul (f g : ℂ → ℂ) (z : ℂ) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar (fun w => f w * g w) z = dbar f z * g z + f z * dbar g z := by
  simp only [dbar, fderiv_mul hf hg, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  ring

theorem dbar_rawP (z w : ℂ) : dbar (rawP z) w = (z-w) * rawP z w := by
  let p (v : ℂ) := (z-v) * conj v
  have hc : HasFDerivAt (fun v : ℂ => z-v) (0 - ContinuousLinearMap.id ℝ ℂ) w :=
    (hasFDerivAt_const z w).sub (hasFDerivAt_id w)
  have hl : HasFDerivAt p _ w := hc.mul (Complex.conjCLE.hasFDerivAt (x := w))
  have he := hl.cexp
  have hform : rawP z = fun v => Complex.exp (p v) := funext (rawP_form z)
  rw [dbar, hform, he.fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply, ContinuousLinearMap.id_apply,
    zero_sub, ContinuousLinearMap.neg_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_one, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem dbar_of_holomorphic (f : ℂ → ℂ) (w : ℂ) (hf : DifferentiableAt ℂ f w) :
    dbar f w = 0 := by
  have h := hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  rw [dbar, h.fderiv]
  change (1 * deriv f w + I * (I * deriv f w))/2 = 0
  rw [← mul_assoc, ← sq, Complex.I_sq]
  ring

theorem rawP_first_holomorphic (w : ℂ) : Differentiable ℂ (fun z => rawP z w) := by
  simp_rw [rawP_form]
  fun_prop

theorem rawP_first_contDiff (w : ℂ) : ContDiff ℝ 1 (fun z => rawP z w) := by
  simp_rw [rawP_form]
  exact ((contDiff_id.sub contDiff_const).mul contDiff_const).cexp

theorem dbar_rawP_first (z w : ℂ) : dbar (fun v => rawP v w) z = 0 :=
  dbar_of_holomorphic _ _ (rawP_first_holomorphic w z)

theorem weighted_derivative (z : ℂ) (f : ℂ → ℂ) (hf : ContDiff ℝ 1 f) (w : ℂ) :
    dbar (fun v => rawP z v * f v) w = (z-w) * (rawP z w * f w) + rawP z w * dbar f w := by
  rw [dbar_mul _ _ _ ((rawP_contDiff z).differentiable le_rfl w) (hf.differentiable le_rfl w), dbar_rawP]
  ring

theorem weighted_diagonal (z : ℂ) : rawP z z = 1 := by simp [rawP_form]

private theorem compact_calculation (z : ℂ) (f : ℂ → ℂ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hInt : Integrable (fun w => dbar (fun v => rawP z v * f v) w / (w-z)))
    (hId : (∫ w, dbar (fun v => rawP z v * f v) w / (w-z)) = -(Real.pi : ℂ) * (rawP z z * f z)) :
    Integrable (fun w => rawP z w * f w) area ∧
    Integrable (fun w => rawC z w * dbar f w) area ∧
    (∫ w, rawC z w * dbar f w ∂area) = f z - ∫ w, rawP z w * f w ∂area := by
  let G (w : ℂ) := dbar (fun v => rawP z v * f v) w / (w-z)
  let P (w : ℂ) := rawP z w * f w
  let C (w : ℂ) := rawC z w * dbar f w
  have hP : Integrable P := ((rawP_contDiff z).continuous.mul hf.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hI : Integrable G area := hInt.smul_measure ENNReal.ofReal_ne_top
  have hp : Integrable P area := hP.smul_measure ENNReal.ofReal_ne_top
  have he : C =ᵐ[area] fun w => -G w - P w := by
    filter_upwards [diagonal_null z] with w hw
    dsimp only [C, G, P, rawC]
    rw [weighted_derivative z f hf w]
    have hzw : z-w ≠ 0 := sub_ne_zero.mpr hw
    rw [show w-z = -(z-w) by ring, div_neg, neg_neg]
    field_simp [hzw]
  have hG : (∫ w, G w ∂area) = -f z := by
    change (∫ w, dbar (fun v => rawP z v * f v) w / (w-z) ∂area) = _
    rw [area, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), hId, weighted_diagonal, one_mul]
    simp only [Complex.real_smul, Complex.ofReal_inv]
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    ring
  refine ⟨hp, (hI.neg.sub hp).congr he.symm, ?_⟩
  change (∫ w, C w ∂area) = f z - ∫ w, P w ∂area
  rw [integral_congr_ae he, integral_sub (f := fun w => -G w) hI.neg hp, integral_neg, hG, neg_neg]

/-- For compactly supported C¹ functions, both defining rows are absolutely integrable
    and the raw normalized-area Cauchy–Green operator satisfies C (dbar f) = f − P f. -/
theorem cauchy_dbar (f : ℂ → ℂ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (z : ℂ) :
    Integrable (fun w => rawP z w * f w) area ∧
    Integrable (fun w => rawC z w * dbar f w) area ∧
    (∫ w, rawC z w * dbar f w ∂area) = f z - ∫ w, rawP z w * f w ∂area := by
  let g (w : ℂ) := rawP z w * f w
  have hg : ContDiff ℝ 1 g := (rawP_contDiff z).mul hf
  have hs : HasCompactSupport g := hc.mul_left
  exact compact_calculation z f hf hc (PolarFundamental.integrable_centered g hg hs z)
    (PolarFundamental.centered g hg hs z)

end AD470.CauchyLeftIdentity
