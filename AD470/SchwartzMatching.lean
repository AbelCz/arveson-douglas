import AD470.SchwartzLines
import AD470.CauchyCore
import AD470.ExteriorHomotopy

/-! The concrete differentiated coordinate identities and their specialization
to the finite form homotopy on scalar Schwartz half-densities. -/
noncomputable section
open scoped SchwartzMap
namespace AD470.SchwartzMatching
open SchwartzKernel ConjugatedCauchy GaussianKernelBounds ExteriorHomotopy
variable {k : ℕ}

theorem cauchy_after_derivative (j : Fin k) (f : Core k) :
    coordinateCLM .cauchyGreen j (gaussianDerivative j f) = f - coordinateCLM .bargmann j f := by
  ext x
  have hb (z : ℂ) : ‖derivative (slice j x f) z‖ ≤ SchwartzMap.seminorm ℂ 0 0 (gaussianDerivative j f) := by
    rw [slice_derivative]
    exact slice_bound j x (gaussianDerivative j f) z
  have h := CauchyCore.left_bounded _ (slice_smooth j x f) _ _
    (slice_bound j x f) hb (x j)
  rw [slice_derivative,← slice_kernel,← slice_kernel] at h
  simpa only [slice,Function.update_eq_self,SchwartzMap.sub_apply] using h

theorem derivative_after_cauchy (j : Fin k) (f : Core k) :
    gaussianDerivative j (coordinateCLM .cauchyGreen j f) = f := by
  ext x
  have hs : ContDiff ℝ 1 (op .cauchyGreen (slice j x f)) := by
    rw [← slice_kernel]
    exact slice_smooth j x _
  have h := CauchyCore.right_bounded _ (slice_smooth j x f) _ (slice_bound j x f) hs (x j)
  rw [← slice_kernel,slice_derivative] at h
  simpa only [slice,Function.update_eq_self] using h

def D (j : Fin k) : Core k →+ Core k := (gaussianDerivative j).toLinearMap.toAddMonoidHom
def C (j : Fin k) : Core k →+ Core k := (coordinateCLM .cauchyGreen j).toLinearMap.toAddMonoidHom
def P (j : Fin k) : Core k →+ Core k := (coordinateCLM .bargmann j).toLinearMap.toAddMonoidHom

theorem form_identity (u : Form (Core k) k) :
    differential k D (homotopy k C P u) + homotopy k C P (differential k D u) =
      u - projection k P u :=
  homotopy_identity D C P derivative_after_cauchy cauchy_after_derivative
    (fun _ _ h f => commute_gaussianDerivative .cauchyGreen h f)
    (fun _ _ h f => commute_gaussianDerivative .bargmann h f) u

theorem positive_primitive (p : ℕ) (u : Form (Core k) k) (hu : Pure u (p+1))
    (hc : differential k D u = 0) :
    Pure (homotopy k C P u) p ∧ differential k D (homotopy k C P u) = u :=
  positive_closed_primitive D C P derivative_after_cauchy cauchy_after_derivative
    (fun _ _ h f => commute_gaussianDerivative .cauchyGreen h f)
    (fun _ _ h f => commute_gaussianDerivative .bargmann h f) p u hu hc

end AD470.SchwartzMatching
