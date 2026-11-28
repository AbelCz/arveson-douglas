import AD470.DABlockShift
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Adjointness of coordinate multiplication and the normalized backward
derivative in the finite Drury–Arveson Hilbert blocks. -/
noncomputable section
open MvPolynomial
open scoped BigOperators ComplexConjugate InnerProductSpace
namespace AD470.DAGrade
variable {d : ℕ}

private theorem weighted_coeff (i : Fin d) (a : Fin d →₀ ℕ) (f : Poly d) :
    coeff a (X i * pderiv i f) = (a i : ℂ) * coeff a f := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial b z =>
    rw [X_mul_pderiv_monomial,coeff_smul,nsmul_eq_mul]
    by_cases h : b = a
    · rw [h]
    · simp [coeff_monomial,h]
  | add p q hp hq => rw [map_add,mul_add,coeff_add,hp,hq,coeff_add,mul_add]

theorem coeff_derivative (i : Fin d) (a : Fin d →₀ ℕ) (f : Poly d) :
    coeff a (pderiv i f) = ((a i : ℂ)+1) * coeff (Finsupp.single i 1 + a) f := by
  rw [← coeff_X_mul a i (pderiv i f),weighted_coeff]
  simp only [Finsupp.add_apply,Finsupp.single_eq_same,Nat.cast_add,Nat.cast_one,add_comm (1:ℂ)]

private theorem factorial_increment (i : Fin d) (a : Fin d →₀ ℕ) :
    factorialWeight (Finsupp.single i 1 + a) = ((a i : ℝ)+1) * factorialWeight a := by
  classical
  let w (j : Fin d) := if i=j then ((a j : ℝ)+1) else 1
  have h (j : Fin d) : ((((Finsupp.single i (1:ℕ)+a : Fin d →₀ ℕ) j).factorial) : ℝ) = w j * ((a j).factorial : ℝ) := by
    by_cases hij : i=j
    · subst j; simp [w,Nat.add_comm 1,Nat.factorial_succ]
    · simp [w,Finsupp.single_apply,hij]
  simp only [factorialWeight,h,Finset.prod_mul_distrib,w,Finset.prod_ite_eq,Finset.mem_univ,if_true]

theorem scale_increment (i : Fin d) (n : ℕ) (a : Fin d →₀ ℕ) :
    scale (n+1) (Finsupp.single i 1 + a)^2 = (scale n a)^2 * (((a i:ℝ)+1)/((n:ℝ)+1)) := by
  have h (m : ℕ) (b : Fin d →₀ ℕ) : scale m b ^ 2 = factorialWeight b / (m.factorial:ℝ) :=
    Real.sq_sqrt (div_nonneg (factorialWeight_nonneg _) (Nat.cast_nonneg _))
  rw [h,h,factorial_increment,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

def raised {n : ℕ} (i : Fin d) (a : Exp d n) : Exp d (n+1) :=
  ⟨Finsupp.single i 1 + a.val, (mem_indices _ _).mpr (by
    rw [Finsupp.degree_add,Finsupp.degree_single,(mem_indices _ _).mp a.property,Nat.add_comm])⟩

theorem repr_monomial {n : ℕ} (a : Exp d n) :
    repr d n (monomial a.val 1) = EuclideanSpace.single a (scale n a.val : ℂ) := by
  classical
  ext b
  by_cases h : a=b
  · subst b
    simp [EuclideanSpace.single_apply]
  · simp [EuclideanSpace.single_apply,repr_apply,coeff_monomial,h,Ne.symm h,show a.val ≠ b.val from fun he => h (Subtype.ext he)]

/-- Grade n+1 to grade n: the Hilbert adjoint of multiplication by Xᵢ is
the polynomial derivative divided by n+1 in the normalized coordinates. -/
theorem shift_adjoint (i : Fin d) (n : ℕ) :
    ContinuousLinearMap.adjoint (shift i n) = back i n := by
  classical
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨f,hf⟩ := coord_surjective (d := d) (n+1) y
  change repr d (n+1) f.val = y at hf
  subst y
  ext a
  let b := raised i a
  have hm : (monomial a.val (1:ℂ)).IsHomogeneous n :=
    isHomogeneous_monomial _ ((mem_indices a.val n).mp a.property)
  have hX : X i * monomial a.val (1:ℂ) = monomial b.val 1 := by
    simp only [X,monomial_mul,one_mul,b,raised]
  have hi := (shift i n).adjoint_inner_right (repr d n (monomial a.val 1)) (repr d (n+1) f.val)
  rw [shift_repr i n _ hm,hX,repr_monomial b,repr_monomial a,
    EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_left] at hi
  simp only [Complex.conj_ofReal,repr_apply] at hi
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (scale_pos n a.val).ne')
  rw [hi,back_repr i n _ f.property,repr_apply,backward,coeff_smul,smul_eq_mul,coeff_derivative]
  have hsc : (scale (n+1) b.val : ℂ)^2 = (scale n a.val : ℂ)^2 *
      (((a.val i:ℂ)+1) / ((n:ℂ)+1)) := by
    simpa only [b,raised,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_div,
      Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_natCast] using
        congrArg Complex.ofReal (scale_increment i n a.val)
  change (scale (n+1) b.val : ℂ) * (scale (n+1) b.val * coeff b.val f.val) = _
  rw [← mul_assoc,← _root_.sq,hsc]
  change _ = (scale n a.val : ℂ) * (scale n a.val * (((n:ℂ)+1)⁻¹ *
    (((a.val i:ℂ)+1) * coeff b.val f.val)))
  ring

end AD470.DAGrade
