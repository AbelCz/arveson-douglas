import AD470.DAGrade
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection

/-! Finite Hilbert blocks in normalized Drury–Arveson monomial coordinates,
including the orthogonal complement of the actual homogeneous ideal. -/
noncomputable section
open MvPolynomial
open scoped BigOperators
namespace AD470.DAGrade
variable {d : ℕ}

abbrev indices (d n : ℕ) := Finset.finsuppAntidiag (Finset.univ : Finset (Fin d)) n
abbrev Exp (d n : ℕ) := ↥(indices d n)
abbrev H (d n : ℕ) := EuclideanSpace ℂ (Exp d n)

theorem degree_eq_sum (a : Fin d →₀ ℕ) : a.degree = ∑ j, a j := by
  exact Finsupp.sum_fintype a (fun _ n => n) (fun _ => rfl)

theorem mem_indices (a : Fin d →₀ ℕ) (n : ℕ) : a ∈ indices d n ↔ a.degree = n := by
  simp [indices, Finset.mem_finsuppAntidiag,degree_eq_sum]

def scale (n : ℕ) (a : Fin d →₀ ℕ) : ℝ := Real.sqrt (factorialWeight a / (n.factorial : ℝ))

theorem scale_pos (n : ℕ) (a : Fin d →₀ ℕ) : 0 < scale n a := by
  apply Real.sqrt_pos.mpr
  apply div_pos _ (by positivity)
  exact Finset.prod_pos fun _ _ => Nat.cast_pos.mpr (Nat.factorial_pos _)

def repr (d n : ℕ) : Poly d →ₗ[ℂ] H d n :=
  (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp (LinearMap.pi
    fun a : Exp d n => (scale n a.val : ℂ) • lcoeff ℂ a.val)

@[simp] theorem repr_apply (n : ℕ) (f : Poly d) (a : Exp d n) :
    repr d n f a = (scale n a.val : ℂ) * coeff a.val f := rfl

theorem repr_sq (n : ℕ) (f : Poly d) (hf : f.IsHomogeneous n) : ‖repr d n f‖^2 = sq n f := by
  classical
  have hsub : f.support ⊆ indices d n := by
    intro a ha
    exact (mem_indices a n).2 (by_contra fun h => mem_support_iff.mp ha (hf.coeff_eq_zero h))
  let term (a : Fin d →₀ ℕ) := factorialWeight a * Complex.normSq (f.coeff a) / (n.factorial : ℝ)
  have hterm (a : Exp d n) : ‖repr d n f a‖^2 = term a.val := by
    rw [repr_apply,norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (scale_pos n a.val).le,
      scale,Real.sq_sqrt (div_nonneg (factorialWeight_nonneg _) (Nat.cast_nonneg _)),
      ← Complex.normSq_eq_norm_sq]
    unfold term
    ring
  rw [PiLp.norm_sq_eq_of_L2,sq,fockSq,Finset.sum_div]
  calc
    _ = ∑ a : Exp d n, term a.val := Finset.sum_congr rfl (fun a _ => hterm a)
    _ = ∑ a ∈ indices d n, term a := Finset.sum_coe_sort _ _
    _ = ∑ a ∈ f.support, term a := (Finset.sum_subset hsub (fun a _ ha => by
      simp [term,not_mem_support_iff.mp ha])).symm

def idealBlock (I : Ideal (Poly d)) (n : ℕ) : Submodule ℂ (H d n) :=
  ((I.restrictScalars ℂ) ⊓ homogeneousSubmodule (Fin d) ℂ n).map (repr d n)

abbrev quotientBlock (I : Ideal (Poly d)) (n : ℕ) := (idealBlock I n)ᗮ

theorem repr_mem (I : Ideal (Poly d)) (n : ℕ) (f : Poly d) (hf : f ∈ I) (hh : f.IsHomogeneous n) :
    repr d n f ∈ idealBlock I n := ⟨f,⟨hf,hh⟩,rfl⟩

/-- Projected DA backward shifts on the original ideal, in the actual
orthogonal complement, have squared bound K/(n+1). -/
theorem projected_backward (I : Ideal (Poly d)) (hI : Graded I) (hdiv : gaussianDivision d I) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (i : Fin d) (F : Poly d), F ∈ I → F.IsHomogeneous (n+1) →
      ‖(quotientBlock I n).orthogonalProjection (repr d n (backward n i F))‖^2 ≤
        K / ((n:ℝ)+1) * ‖repr d (n+1) F‖^2 := by
  obtain ⟨K,hK,h⟩ := backward_distance I hI hdiv
  refine ⟨K,hK,?_⟩
  intro n i F hFI hF
  obtain ⟨g,hg,hh,hb⟩ := h n i F hFI hF
  let Q := quotientBlock I n
  have hz : Q.orthogonalProjection (repr d n g) = 0 :=
    Submodule.orthogonalProjection_eq_zero_iff.mpr
      ((idealBlock I n).le_orthogonal_orthogonal (repr_mem I n g hg hh))
  have he : Q.orthogonalProjection (repr d n (backward n i F - g)) =
      Q.orthogonalProjection (repr d n (backward n i F)) := by
    rw [map_sub,map_sub,hz,sub_zero]
  have hhom : (backward n i F).IsHomogeneous n :=
    (homogeneousSubmodule (Fin d) ℂ n).smul_mem _ (by simpa using (hF.pderiv (i := i)))
  change ‖Q.orthogonalProjection _‖^2 ≤ _
  rw [← he,repr_sq _ F hF]
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (Q.orthogonalProjection.le_of_opNorm_le
    Q.orthogonalProjection_norm_le _) 2) ?_
  simpa only [one_mul,repr_sq _ _ (hhom.sub hh)] using hb

end AD470.DAGrade
