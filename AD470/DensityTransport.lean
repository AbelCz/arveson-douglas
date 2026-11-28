import AD470.SchwartzLines
import AD470.WeakDolbeault
import AD470.GaussianTwist

/-! Removing the product Gaussian half-density conjugates the ordinary
coordinate Wirtinger derivative to its linear-potential counterpart. -/
noncomputable section
open Complex
open scoped ContDiff BigOperators
namespace AD470.DensityTransport
open WeakDolbeault ConjugatedCauchy PolarDerivatives
variable {k : ℕ}

def U (x : Space k) : ℂ := ∏ i, weight (x i)

theorem U_ne (x : Space k) : U x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => weight_ne (x i))

theorem U_smooth : ContDiff ℝ ∞ (U : Space k → ℂ) :=
  contDiff_prod (fun i _ => weight_smooth.comp (ContinuousLinearMap.proj i : Space k →L[ℝ] ℂ).contDiff)

theorem euclidean_half (z : EuclideanSpace ℂ (Fin k)) :
    U (fun i => z i) = (GaussianTwist.half z : ℂ) := by
  unfold U weight GaussianKernelBounds.half GaussianTwist.half
  rw [← Complex.ofReal_prod,← Real.exp_sum, PiLp.norm_sq_eq_of_L2]
  congr 2
  simp only [← Finset.sum_div,← Finset.sum_neg_distrib]

private theorem partial_slice (j : Fin k) (x : Space k) (f : Space k → ℂ)
    (hf : DifferentiableAt ℝ f x) :
    dbar (f ∘ Function.update x j) (x j) = dbarCoord j f x := by
  have hsingle (v : ℂ) :
      (ContinuousLinearMap.pi (Pi.single j (ContinuousLinearMap.id ℝ ℂ)) : ℂ →L[ℝ] Space k) v = Pi.single j v := by
    funext i
    by_cases hi : i=j
    · subst i; simp
    · simp [Pi.single_eq_of_ne hi]
  have h := hasFDerivAt_update (𝕜 := ℝ) (i := j) x (x j)
  have hf' : DifferentiableAt ℝ f (Function.update x j (x j)) := by simpa using hf
  rw [dbar,(hf'.hasFDerivAt.comp _ h).fderiv]
  simp only [dbarCoord,ContinuousLinearMap.comp_apply,Function.update_eq_self,hsingle]

theorem partial_U (j : Fin k) (x : Space k) : dbarCoord j U x = -(x j/2)*U x := by
  let c := ∏ i ∈ Finset.univ.erase j, weight (x i)
  have hsplit (z : ℂ) : U (Function.update x j z) = weight z * c := by
    rw [U,← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have h0 : U x = weight (x j) * c := by simpa using hsplit (x j)
  rw [← partial_slice j x U (U_smooth.differentiable (by simp) x),
    show U ∘ Function.update x j = (fun z => weight z * c) from funext hsplit]
  rw [CauchyLeftIdentity.dbar_mul _ _ _ (weight_smooth.differentiable (by simp) _) (differentiableAt_const c),
    weight_derivative,h0]
  simp [dbar]
  ring

/-- The derivative identity holds already under real differentiability at the point. -/
theorem intertwine (j : Fin k) (x : Space k) (f : Space k → ℂ) (hf : DifferentiableAt ℝ f x) :
    U x * dbarCoord j (fun y => f y/U y) x = dbarCoord j f x + x j/2 * f x := by
  let g (y : Space k) := f y/U y
  have hu := U_smooth.differentiable (by simp) x
  have hg : DifferentiableAt ℝ g x  := by
    simpa only [g,div_eq_mul_inv] using hf.mul (hu.inv (U_ne _))
  have h := partial_mul j U g x hu hg
  have he : (fun y => U y * g y) = f := funext fun y => by dsimp [g]; field_simp [U_ne]
  rw [he,partial_U] at h
  have hcancel : (-(x j/2) * U x) * g x = -(x j/2 * f x) := by
    dsimp [g]
    field_simp [U_ne]
    ring
  rw [hcancel] at h
  change U x * dbarCoord j g x = _
  linear_combination -h

theorem intertwine_schwartz (j : Fin k) (x : Space k) (f : SchwartzMatching.Core k) :
    U x * dbarCoord j (fun y => f y/U y) x = SchwartzKernel.gaussianDerivative j f x := by
  rw [intertwine j x f f.differentiableAt,SchwartzKernel.gaussianDerivative_apply,dbarCoord]
  simp only [smul_eq_mul]
  ring

end AD470.DensityTransport
