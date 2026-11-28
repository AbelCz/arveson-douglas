import AD470.MollifyApprox
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! Cauchy–Riemann equations in the fixed complex coordinates and
holomorphy of convolutions of a weakly closed scalar field. -/
noncomputable section
open Complex MeasureTheory Filter
open scoped ContDiff BigOperators
namespace AD470.Weyl
open WeakDolbeault DolbeaultMollify
attribute [local instance] DolbeaultMollify.flatHaar
variable {d : ℕ}

/-- The real Fréchet derivative is complex-linear when all coordinate
Wirtinger derivatives vanish. -/
theorem differentiable_of_dbar (F : Space d → ℂ) (hF : Differentiable ℝ F)
    (hzero : ∀ j x, dbarCoord j F x = 0) : Differentiable ℂ F := by
  classical
  intro x
  let D := fderiv ℝ F x
  let L : Space d →L[ℂ] ℂ := ∑ j : Fin d, (D (Pi.single j 1)) • ContinuousLinearMap.proj j
  apply (hasFDerivAt_of_restrictScalars ℝ (f' := L) (hF x).hasFDerivAt _).differentiableAt
  ext v
  have hI (j : Fin d) : D (Pi.single j I) = I * D (Pi.single j 1) := by
    have h := hzero j x
    change (D (Pi.single j 1) + I*D (Pi.single j I))/2 = 0 at h
    have h' := (div_eq_zero_iff.mp h).resolve_right (by norm_num)
    have he := congrArg (fun z : ℂ => I*z) h'
    simp only [mul_add,← mul_assoc,I_mul_I,neg_one_mul,mul_zero] at he
    linear_combination -he
  have hsingle (j : Fin d) (z : ℂ) : D (Pi.single j z) = D (Pi.single j 1) * z := by
    have h : (Pi.single j z : Space d) = z.re • (Pi.single j (1:ℂ) : Space d) + z.im • (Pi.single j I : Space d) := by
      funext l
      by_cases he : l=j
      · subst l; simp [Complex.real_smul,Complex.re_add_im]
      · simp [he]
    rw [h,map_add,map_smul,map_smul,hI,Complex.real_smul,Complex.real_smul]
    conv_rhs => rw [← Complex.re_add_im z]
    ring
  change L v = D v
  calc
    _ = ∑ j : Fin d, D (Pi.single j (v j)) := by
      simp only [L,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.proj_apply,smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => (hsingle j (v j)).symm
    _ = _ := by rw [← map_sum,Finset.univ_sum_single]

private theorem reflect_compact {κ : Space d → ℂ} (hc : HasCompactSupport κ) (x : Space d) :
    HasCompactSupport (fun y => κ (x-y)) := by
  simpa [Function.comp_def,sub_eq_add_neg] using hc.comp_homeomorph ((Homeomorph.neg _).trans (Homeomorph.addLeft x))

theorem entire_smooth (f κ : Space d → ℂ) (hf : LocallyIntegrable f (ProductKernel.flat d))
    (hw : ∀ j, WeakPartial (ProductKernel.flat d) j f 0)
    (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ) : Differentiable ℂ (smooth f κ) := by
  refine differentiable_of_dbar _ ((smooth_regular hf hκ hc).differentiable (by simp)) ?_
  intro j x
  have h := hw j (fun y => κ (x-y)) (hκ.comp (contDiff_const.sub contDiff_id)) (reflect_compact hc x)
  simpa only [partial_reflection _ κ hκ,mul_neg,integral_neg,Pi.zero_apply,zero_mul,integral_zero,
    neg_zero,neg_eq_zero,partial_smooth j hf hκ hc,integral_formula] using h

theorem entire_avg (f : Space d → ℂ) (hf : LocallyIntegrable f (ProductKernel.flat d))
    (hw : ∀ j, WeakPartial (ProductKernel.flat d) j f 0) (m : ℕ) :
    Differentiable ℂ (MollifyApprox.avg m f) := by
  rw [MollifyApprox.avg_on_scalar]
  exact entire_smooth _ _ hf hw (Complex.ofRealCLM.contDiff.comp (MollifyApprox.bump d m).contDiff_normed)
    ((MollifyApprox.bump d m).hasCompactSupport_normed.comp_left (g := Complex.ofReal) Complex.ofReal_zero)

end AD470.Weyl
