import AD470.DAProjection

/-! The forward coordinate multiplier and normalized polynomial derivative
on the finite Drury–Arveson Hilbert blocks of the original ideal. -/
noncomputable section
open MvPolynomial
open scoped BigOperators
namespace AD470.DAGrade
variable {d : ℕ}

abbrev grade (d n : ℕ) := homogeneousSubmodule (Fin d) ℂ n

theorem coord_injective (n : ℕ) : Function.Injective ((repr d n).comp (grade d n).subtype) := by
  intro f g he
  apply Subtype.ext
  apply MvPolynomial.ext
  intro a
  by_cases ha : a.degree = n
  · let i : Exp d n := ⟨a,(mem_indices a n).mpr ha⟩
    have h := congrArg (fun v : H d n => v i) he
    change (scale n a : ℂ) * _ = (scale n a : ℂ) * _ at h
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (scale_pos n a).ne') h
  · have z (q : grade d n) : coeff a q.val = 0 := by
      exact MvPolynomial.IsHomogeneous.coeff_eq_zero q.property ha
    simp [z]

theorem coord_surjective (n : ℕ) : Function.Surjective ((repr d n).comp (grade d n).subtype) := by
  classical
  intro v
  let q : Poly d := ∑ a : Exp d n, monomial a.val (v a / (scale n a.val : ℂ))
  have hq : q ∈ grade d n := (grade d n).sum_mem fun a _ =>
    isHomogeneous_monomial _ ((mem_indices a.val n).mp a.property)
  refine ⟨⟨q,hq⟩,?_⟩
  ext a
  change (scale n a.val : ℂ) * coeff a.val q = v a
  have h : coeff a.val q = v a / (scale n a.val : ℂ) := by
    rw [show q = _ from rfl, coeff_sum]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      rw [coeff_monomial,if_neg (fun h => hba (Subtype.ext h))]
    · simp
  rw [h]
  field_simp [Complex.ofReal_ne_zero.mpr (scale_pos n a.val).ne']

def coordEquiv (d n : ℕ) : grade d n ≃ₗ[ℂ] H d n :=
  LinearEquiv.ofBijective _ ⟨coord_injective n,coord_surjective n⟩

def shift (i : Fin d) (n : ℕ) : H d n →L[ℂ] H d (n+1) :=
  ((repr d (n+1)).comp ((LinearMap.mul ℂ (Poly d) (X i)).comp
      ((grade d n).subtype.comp (coordEquiv d n).symm.toLinearMap))).toContinuousLinearMap

def back (i : Fin d) (n : ℕ) : H d (n+1) →L[ℂ] H d n :=
  ((repr d n).comp (((((n:ℂ)+1)⁻¹) • (pderiv i).toLinearMap).comp
      ((grade d (n+1)).subtype.comp (coordEquiv d (n+1)).symm.toLinearMap))).toContinuousLinearMap

theorem shift_repr (i : Fin d) (n : ℕ) (f : Poly d) (hf : f.IsHomogeneous n) :
    shift i n (repr d n f) = repr d (n+1) (X i * f) := by
  let q : grade d n := ⟨f,hf⟩
  change repr d (n+1) (X i * ((coordEquiv d n).symm (coordEquiv d n q)).val) = _
  rw [LinearEquiv.symm_apply_apply]

theorem back_repr (i : Fin d) (n : ℕ) (f : Poly d) (hf : f.IsHomogeneous (n+1)) :
    back i n (repr d (n+1) f) = repr d n (backward n i f) := by
  let q : grade d (n+1) := ⟨f,hf⟩
  change repr d n (backward n i ((coordEquiv d (n+1)).symm (coordEquiv d (n+1) q)).val) = _
  rw [LinearEquiv.symm_apply_apply]

theorem back_defect (I : Ideal (Poly d)) (hI : Graded I) (hdiv : gaussianDivision d I) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (i : Fin d) (v : idealBlock I (n+1)),
      ‖(quotientBlock I n).orthogonalProjection (back i n v.val)‖^2 ≤
        K / ((n:ℝ)+1) * ‖v.val‖^2 := by
  obtain ⟨K,hK,h⟩ := projected_backward I hI hdiv
  refine ⟨K,hK,fun n i v => ?_⟩
  obtain ⟨f,⟨hf,hh⟩,he⟩ := v.property
  rw [← he, back_repr i n f hh]
  exact h n i f hf hh

end AD470.DAGrade
