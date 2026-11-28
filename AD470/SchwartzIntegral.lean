import Mathlib.Analysis.Distribution.SchwartzSpace
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Integrating parameter-dependent smooth maps when each order of
differentiation admits a uniform integrable bound. -/
noncomputable section
open MeasureTheory Filter Function
open scoped ContDiff Topology
namespace AD470.SchwartzIntegral

variable {A E F : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem taylor (μ : Measure A) (B : A → E → F) (hs : ∀ a, ContDiff ℝ ∞ (B a))
    (hm : ∀ n x, AEStronglyMeasurable (fun a => iteratedFDeriv ℝ n (B a) x) μ)
    (hd : ∀ n, ∃ bound : A → ℝ, Integrable bound μ ∧
      ∀ a x, ‖iteratedFDeriv ℝ n (B a) x‖ ≤ bound a) :
    HasFTaylorSeriesUpTo ∞ (fun x => ∫ a, B a x ∂μ)
      (fun x n => ∫ a, iteratedFDeriv ℝ n (B a) x ∂μ) := by
  have hint (n : ℕ) (x : E) : Integrable (fun a => iteratedFDeriv ℝ n (B a) x) μ := by
    obtain ⟨b,hb,h⟩ := hd n
    exact hb.mono' (hm n x) (.of_forall (fun a => h a x))
  have hstep (n : ℕ) (x : E) :
      HasFDerivAt (fun y => ∫ a, iteratedFDeriv ℝ n (B a) y ∂μ)
        ((∫ a, iteratedFDeriv ℝ (n+1) (B a) x ∂μ).curryLeft) x := by
    let T : (E [×(n+1)]→L[ℝ] F) ≃ₗᵢ[ℝ] (E →L[ℝ] E [×n]→L[ℝ] F) := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F)
    rw [show (∫ a, iteratedFDeriv ℝ (n+1) (B a) x ∂μ).curryLeft =
          ∫ a, T (iteratedFDeriv ℝ (n+1) (B a) x) ∂μ by
      change T (∫ a, iteratedFDeriv ℝ (n+1) (B a) x ∂μ) = _
      exact (LinearIsometry.integral_comp_comm (μ := μ) (𝕜 := ℝ)
        (E := E [×(n+1)]→L[ℝ] F) (F := E →L[ℝ] E [×n]→L[ℝ] F) T.toLinearIsometry
        (fun a => iteratedFDeriv ℝ (n+1) (B a) x)).symm]
    obtain ⟨b,hb,h⟩ := hd (n+1)
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun y a =>
      T (iteratedFDeriv ℝ (n+1) (B a) y)) (ε := 1) zero_lt_one
      (.of_forall (hm n)) (hint n x) (T.continuous.comp_aestronglyMeasurable (hm _ _))
      ?_ hb ?_
    · exact .of_forall (fun a y _ => by simpa only [T.norm_map] using h a y)
    · exact .of_forall (fun a y _ =>
        ((hs a).differentiable_iteratedFDeriv (m := n) (by exact_mod_cast ENat.coe_lt_top n) y).hasFDerivAt)
  constructor
  · intro x
    rw [ContinuousMultilinearMap.curry0_apply, ContinuousMultilinearMap.integral_apply (hint 0 x)]
    simp [iteratedFDeriv_zero_apply]
  · exact fun n _ x => hstep n x
  · intro n _
    apply Differentiable.continuous (𝕜 := ℝ)
    exact fun x => (hstep n x).differentiableAt

omit [CompleteSpace F] in
/-- Smooth dependence of the partial derivatives in both variables. -/
theorem joint_iterated {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {B : P → E → F} (hs : ContDiff ℝ ∞ (Function.uncurry B)) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : P × E => iteratedFDeriv ℝ n (B p.1) p.2) := by
  induction n with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.contDiff.comp hs
  | succ n ih =>
    have h : ContDiff ℝ ∞ (fun p : P × E => fderiv ℝ (iteratedFDeriv ℝ n (B p.1)) p.2) := by
      apply ContDiff.fderiv (m := ∞) (g := fun p : P × E => p.2) _ contDiff_snd (by simp)
      exact ih.comp (contDiff_fst.fst.prodMk contDiff_snd)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F).symm.toContinuousLinearEquiv.contDiff.comp h

end AD470.SchwartzIntegral
