import AD470.CauchyLeftIdentity
import AD470.CauchyRightIdentity

/-! Conjugation of the two one-variable differential identities by the
actual Gaussian half-density. Pairings with test functions are bilinear. -/
noncomputable section
open Complex MeasureTheory
open scoped ComplexConjugate ContDiff
namespace AD470.ConjugatedCauchy
open GaussianKernelBounds PolarDerivatives CauchyLeftIdentity

def weight (z : ℂ) : ℂ := (half z : ℂ)
def derivative (f : ℂ → ℂ) (z : ℂ) : ℂ := dbar f z + z/2 * f z
def testDerivative (f : ℂ → ℂ) (z : ℂ) : ℂ := dbar f z - z/2 * f z
def op (K : Kind) (f : ℂ → ℂ) (z : ℂ) : ℂ := ∫ w, K.kernel z w * f w ∂area

theorem weight_ne (z : ℂ) : weight z ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
theorem weight_form (z : ℂ) : weight z = Complex.exp ((-1/2:ℂ)*(z*conj z)) := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,weight,half,Complex.ofReal_exp]
  congr 1
  push_cast
  ring

theorem weight_smooth : ContDiff ℝ ∞ weight := by
  rw [show weight = fun z => Complex.exp ((-1/2:ℂ)*(z*conj z)) from funext weight_form]
  exact (contDiff_const.mul (contDiff_id.mul Complex.conjCLE.contDiff)).cexp

theorem weight_derivative (z : ℂ) : dbar weight z = -(z/2) * weight z := by
  let q (w : ℂ) := (-1/2:ℂ)*(w*conj w)
  have h := (((hasFDerivAt_id z).mul (Complex.conjCLE.hasFDerivAt (x := z))).const_mul (-1/2:ℂ)).cexp
  rw [show weight = fun w => Complex.exp (q w) from funext weight_form]
  have he : HasFDerivAt (fun w => Complex.exp (q w)) _ z := h
  rw [dbar,he.fderiv]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearEquiv.coe_coe,Complex.conjCLE_apply,
    map_one,Complex.conj_I,id_eq,q]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem weighted_deriv (f : ℂ → ℂ) (z : ℂ) (hf : DifferentiableAt ℝ f z) :
    dbar (fun w => weight w * f w) z = weight z * testDerivative f z := by
  rw [dbar_mul _ _ _ (weight_smooth.differentiable (by simp) z) hf,weight_derivative,testDerivative]
  ring

theorem unweighted_deriv (f : ℂ → ℂ) (z : ℂ) (hf : DifferentiableAt ℝ f z) :
    weight z * dbar (fun w => f w / weight w) z = derivative f z := by
  let g := fun w => f w / weight w
  have hg : DifferentiableAt ℝ g z := by
    simpa only [g,div_eq_mul_inv] using hf.mul ((weight_smooth.inv weight_ne).differentiable (by simp) z)
  have h := weighted_deriv g z hg
  have hinv : (fun w => weight w * g w) = f := funext fun w => by dsimp [g]; field_simp [weight_ne]
  rw [hinv,testDerivative] at h
  have hz : weight z * (z/2*g z) = z/2*f z := by
    dsimp [g]
    field_simp [weight_ne]
    ring
  rw [mul_sub,hz] at h
  exact eq_add_of_sub_eq h.symm

def raw (K : Kind) := match K with
  | .bargmann => rawP
  | .cauchyGreen => rawC

theorem op_conjugate (K : Kind) (f : ℂ → ℂ) (z : ℂ) :
    op K f z = weight z * ∫ w, raw K z w * (f w / weight w) ∂area := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with w
  cases K <;> simp [op,Kind.kernel,normalized,raw,weight] <;> ring

theorem left_identity (f : ℂ → ℂ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (z : ℂ) :
    op .cauchyGreen (derivative f) z = f z - op .bargmann f z := by
  let g := fun w => f w / weight w
  have hg : ContDiff ℝ 1 g := by
    simpa only [g,div_eq_mul_inv] using hf.mul ((weight_smooth.inv weight_ne).of_le (by simp))
  have hs : HasCompactSupport g := by
    simpa only [g,div_eq_mul_inv,Pi.mul_apply] using (hc.mul_right (f' := fun z => (weight z)⁻¹))
  have h := (cauchy_dbar g hg hs z).2.2
  have hd : (fun w => derivative f w / weight w) = dbar g := by
    funext w
    rw [← unweighted_deriv f w (hf.differentiable le_rfl w)]
    field_simp [weight_ne,g]
  rw [op_conjugate,op_conjugate]
  simp_rw [show ∀ w, derivative f w / weight w = dbar g w from congrFun hd]
  change weight z * (∫ w, rawC z w * dbar g w ∂area) = f z - weight z * ∫ w, rawP z w * g w ∂area
  rw [h,mul_sub,show weight z * g z = f z by dsimp [g]; field_simp [weight_ne]]

theorem weak_right_identity (f φ : ℂ → ℂ) (hf : Continuous f) (hc : HasCompactSupport f)
    (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    (∫ z, op .cauchyGreen f z * testDerivative φ z ∂area) = -(∫ z, f z*φ z ∂area) := by
  let g := fun w => f w / weight w
  let ψ := fun w => weight w * φ w
  have hs' : HasCompactSupport g := by
    simpa only [g,div_eq_mul_inv,Pi.mul_apply] using (hc.mul_right (f' := fun z => (weight z)⁻¹))
  have he := CauchyRightIdentity.weak_right_inverse g ψ (hf.div weight_smooth.continuous weight_ne)
    hs' ((weight_smooth.of_le (by simp)).mul hφ)
    (show HasCompactSupport ψ from hs.mul_left)
  have hL (z : ℂ) : op .cauchyGreen f z * testDerivative φ z =
      CauchyRightIdentity.cauchy g z * dbar ψ z := by
    rw [op_conjugate,weighted_deriv φ z (hφ.differentiable le_rfl z)]
    change (weight z * CauchyRightIdentity.cauchy g z) * _ = _
    ring
  have hR (z : ℂ) : g z * ψ z = f z * φ z := by dsimp [g,ψ]; field_simp [weight_ne]; ring
  simp_rw [hL]
  simpa only [hR] using he

end AD470.ConjugatedCauchy
