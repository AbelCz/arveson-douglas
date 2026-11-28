import AD470.GaussianKernelBounds
import Mathlib.Analysis.Distribution.SchwartzSpace
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The exact displacement formula and its Schwartz estimates for a coordinate
of a finite product of complex planes, using normalized planar area. -/
noncomputable section
open MeasureTheory Complex
open scoped ComplexConjugate SchwartzMap ContDiff
namespace AD470.SchwartzKernel
open GaussianKernelBounds

abbrev Coord (k : ℕ) := Fin k → ℂ

def circle (t : ℝ) : ℂ := Complex.exp ((t:ℂ)*I)
def phase (z u : ℂ) : ℂ := circle (-(z * conj u).im)

def amplitude (K : Kind) (u : ℂ) : ℂ := match K with
  | .bargmann => (half u : ℂ)
  | .cauchyGreen => (half u : ℂ) / u

theorem norm_phase (z u : ℂ) : ‖phase z u‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem normalized_displacement (K : Kind) (z u : ℂ) :
    K.kernel z (z-u) = amplitude K u * phase z u := by
  have hP : normalized rawP z (z-u) = (half u : ℂ) * phase z u := by
    unfold normalized rawP half phase circle
    simp only [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_sub]
    congr 1
    have hsq (v : ℂ) : ‖v‖^2 = v.re^2 + v.im^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    apply Complex.ext <;> simp [hsq, Complex.mul_re,Complex.mul_im,Complex.div_ofNat_re,
      Complex.div_ofNat_im, sq] <;> ring
  cases K with
  | bargmann => exact hP
  | cauchyGreen =>
    change normalized rawC z (z-u) = (half u : ℂ)/u * phase z u
    calc
      _ = normalized rawP z (z-u) / u := by unfold normalized rawC; rw [sub_sub_cancel]; ring
      _ = _ := by rw [hP]; ring

theorem amplitude_profile (K : Kind) (d : ℕ) (u : ℂ) :
    (1+‖u‖)^d * ‖amplitude K u‖ = radial K.q d u := by
  have h := K.profile d 0 (0-u)
  rw [normalized_displacement, norm_mul, norm_phase, mul_one,sub_sub_cancel] at h
  exact h

theorem measurable_amplitude (K : Kind) : Measurable (amplitude K) := by
  cases K <;> unfold amplitude half <;> fun_prop

def argument {k : ℕ} (j : Fin k) (u : ℂ) : Coord k →L[ℝ] ℝ :=
  -Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ).flip (conj u) |>.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℂ) j))

@[simp] theorem argument_apply {k : ℕ} (j : Fin k) (u : ℂ) (x : Coord k) :
    argument j u x = -(x j * conj u).im := rfl

theorem norm_argument {k : ℕ} (j : Fin k) (u : ℂ) : ‖argument j u‖ ≤ ‖u‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  simp only [argument_apply,norm_neg,Real.norm_eq_abs]
  apply (Complex.abs_im_le_norm _).trans
  rw [norm_mul,Complex.norm_conj,mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (norm_nonneg u)

private theorem circle_deriv (t : ℝ) : HasDerivAt circle (circle t * I) t := by
  simpa [circle] using ((ofRealCLM.hasDerivAt (x := t)).mul_const I).cexp

private theorem circle_iter (m : ℕ) (t : ℝ) : iteratedDeriv m circle t = I^m * circle t := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv m circle = _ from funext ih]
    simpa [pow_succ,mul_assoc,mul_comm,mul_left_comm] using ((circle_deriv t).const_mul (I^m)).deriv

theorem phase_bound {k : ℕ} (j : Fin k) (u : ℂ) (n : ℕ) (x : Coord k) :
    ‖iteratedFDeriv ℝ n (fun y : Coord k => phase (y j) u) x‖ ≤ ‖u‖^n := by
  have hs : ContDiff ℝ ∞ circle := Complex.contDiff_exp.comp (ofRealCLM.contDiff.mul contDiff_const)
  change ‖iteratedFDeriv ℝ n (circle ∘ argument j u) x‖ ≤ _
  rw [(argument j u).iteratedFDeriv_comp_right hs x (by exact_mod_cast (le_top : (n : ENat) ≤ ⊤))]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,circle_iter,norm_mul,norm_pow,Complex.norm_I,
    one_pow,one_mul, show ‖circle (argument j u x)‖ = 1 from Complex.norm_exp_ofReal_mul_I _]
  simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_argument j u) n

end AD470.SchwartzKernel
