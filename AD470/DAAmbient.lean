import AD470.DABlockShift

/-! The exact uncompressed forward/backward commutator on each positive
Drury–Arveson Hilbert block, with the normalization at that degree. -/
noncomputable section
open MvPolynomial
namespace AD470.DAGrade
variable {d : ℕ}

private theorem polynomial_commutator (i j : Fin d) (n : ℕ) (f : Poly d) :
    backward (n+1) i (X j * f) - X j * backward n i f =
      (((n:ℂ)+2)⁻¹) • ((if j = i then f else 0) - X j * backward n i f) := by
  have hd : pderiv i (X j * f) = (if j = i then f else 0) + X j * pderiv i f := by
    rw [pderiv_mul,pderiv_X]
    split <;> rename_i h <;> simp [h,Pi.single_apply]
  let a : ℂ := ((n:ℂ)+2)⁻¹
  let b : ℂ := ((n:ℂ)+1)⁻¹
  have hab : a-b = -(a*b) := by
    have h1 : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (by positivity : (n:ℝ)+1 ≠ 0)
    have h2 : (n:ℂ)+2 ≠ 0 := by exact_mod_cast (by positivity : (n:ℝ)+2 ≠ 0)
    dsimp [a,b]
    field_simp
    ring
  simp only [backward,Nat.cast_add,Nat.cast_one,show (n:ℂ)+1+1 = n+2 by ring,
    hd,mul_smul_comm,smul_sub,smul_add,smul_smul]
  change a • _ + a • (X j * pderiv i f) - b • _ = a • _ - (a*b) • _
  rw [add_sub_assoc,← sub_smul,hab,neg_smul,sub_eq_add_neg]

theorem ambient_succ (i j : Fin d) (n : ℕ) (v : H d (n+1)) :
    back i (n+1) (shift j (n+1) v) - shift j n (back i n v) =
      (((n:ℂ)+2)⁻¹) • ((if j = i then v else 0) - shift j n (back i n v)) := by
  obtain ⟨f,hfv⟩ := (coordEquiv d (n+1)).surjective v
  change repr d (n+1) f.val = v at hfv
  rw [← hfv, shift_repr _ _ _ f.property, back_repr _ _ _ f.property]
  have hprod : (X j * f.val).IsHomogeneous ((n+1)+1) := by
    simpa only [add_comm 1 (n+1)] using (isHomogeneous_X (R := ℂ) j).mul f.property
  have hder : (backward n i f.val).IsHomogeneous n :=
    (grade d n).smul_mem _ (by simpa using (f.property.pderiv (i := i)))
  rw [back_repr _ _ _ hprod,shift_repr _ _ _ hder,← map_sub,polynomial_commutator,map_smul,map_sub]
  split <;> simp

end AD470.DAGrade
