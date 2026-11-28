import AD470.FinalEndpoint
import AD470.ExactProjection
noncomputable section
namespace AD470.DAGrade
open MvPolynomial ContinuousLinearMap
open scoped ENNReal InnerProductSpace
variable {d : ℕ}

def ambientCoordinateShift (i : Fin d) :=
  @AD470.PrivateShift.forward (H d)
    (fun n => inferInstanceAs (NormedAddCommGroup (H d n)))
    (fun n => inferInstanceAs (InnerProductSpace ℂ (H d n)))
    (shift i) (fun n => opNorm_le_bound _ zero_le_one (fun v => by
      simpa only [one_mul] using private_shift_contract i n v))

def exact_compressed_coordinate_conjugacy (I : Ideal (Poly d)) (i : Fin d) :=
  @AD470.PrivateAmbient.actual_compression_conjugacy (H d)
    (fun n => inferInstanceAs (NormedAddCommGroup (H d n)))
    (fun n => inferInstanceAs (InnerProductSpace ℂ (H d n)))
    (fun n => inferInstanceAs (CompleteSpace (H d n)))
    (idealBlock I) (shift i) (ambientCoordinateShift i) (private_quotient_shift I i)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

theorem ambient_shift_homogeneous_polynomial (i : Fin d) (n : ℕ) (f : Poly d)
    (hf : f.IsHomogeneous n) :
    ambientCoordinateShift i (polynomialVector f) = polynomialVector (X i * f) := by
  have hm : (X i * f).IsHomogeneous (n+1) := by
    simpa only [Nat.add_comm] using (isHomogeneous_X ℂ i).mul hf
  rw [polynomialVector_of_hom f n hf, polynomialVector_of_hom _ (n+1) hm]
  apply lp.ext
  funext m
  cases m with
  | zero =>
    change 0 = (lp.single 2 (n+1) (repr d (n+1) (X i*f))) 0
    rw [lp.single_apply_ne _ _ _ (by omega : 0 ≠ n+1)]
  | succ m =>
    change shift i m ((lp.single 2 n (repr d n f)) m) =
      (lp.single 2 (n+1) (repr d (n+1) (X i*f))) (m+1)
    by_cases h : m=n
    · subst m
      rw [lp.single_apply_self,lp.single_apply_self,shift_repr i n f hf]
    · rw [lp.single_apply_ne _ _ _ h,
        lp.single_apply_ne _ _ _ (by omega : m+1 ≠ n+1),map_zero]

#check exact_compressed_coordinate_conjugacy
#print axioms exact_compressed_coordinate_conjugacy
#print axioms ambient_shift_homogeneous_polynomial
end AD470.DAGrade
