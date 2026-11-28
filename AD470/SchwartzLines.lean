import Mathlib.Analysis.Calculus.FDeriv.Pi
import AD470.SchwartzTransverse
import AD470.ConjugatedCauchy

/-! Restriction of the actual normalized coordinate operators and
Wirtinger derivatives to an affine coordinate line. -/
noncomputable section
open MeasureTheory Complex
open scoped ContDiff SchwartzMap
namespace AD470.SchwartzMatching
open SchwartzKernel GaussianKernelBounds ConjugatedCauchy
abbrev Core (k : ℕ) := SchwartzMap (Coord k) ℂ

def slice {k : ℕ} (j : Fin k) (x : Coord k) (f : Coord k → ℂ) (z : ℂ) :=
  f (Function.update x j z)

theorem slice_smooth {k : ℕ} (j : Fin k) (x : Coord k) (f : Core k) :
    ContDiff ℝ 1 (slice j x f) := (f.smooth 1).comp (contDiff_update 1 x j)

theorem slice_bound {k : ℕ} (j : Fin k) (x : Coord k) (f : Core k) (z : ℂ) :
    ‖slice j x f z‖ ≤ SchwartzMap.seminorm ℂ 0 0 f :=
  f.norm_le_seminorm ℂ _

theorem slice_kernel {k : ℕ} (K : Kind) (j : Fin k) (x : Coord k) (f : Core k) :
    slice j x (coordinateCLM K j f) = op K (slice j x f) := by
  funext z
  simp only [slice,coordinateCLM_apply,Function.update_self,Function.update_idem,smul_eq_mul,op]

theorem slice_derivative {k : ℕ} (j : Fin k) (x : Coord k) (f : Core k) :
    derivative (slice j x f) = slice j x (gaussianDerivative j f) := by
  funext z
  have hsingle (v : ℂ) :
      (ContinuousLinearMap.pi (Pi.single j (ContinuousLinearMap.id ℝ ℂ)) : ℂ →L[ℝ] Coord k) v = Pi.single j v := by
    funext i
    by_cases hi : i=j
    · subst i; simp
    · simp [Pi.single_eq_of_ne hi]
  have h := f.differentiableAt.hasFDerivAt.comp z (hasFDerivAt_update (𝕜 := ℝ) (i := j) x z)
  unfold derivative PolarDerivatives.dbar
  change ((fderiv ℝ (⇑f ∘ Function.update x j) z) 1 + I * (fderiv ℝ (⇑f ∘ Function.update x j) z) I)/2 +
    z/2 * f (Function.update x j z) = _
  rw [h.fderiv]
  simp only [slice,gaussianDerivative_apply,smul_eq_mul,Function.update_self,ContinuousLinearMap.comp_apply,hsingle]
  ring

end AD470.SchwartzMatching
