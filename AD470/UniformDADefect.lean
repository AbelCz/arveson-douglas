import AD470.DABlockShift
import AD470.UniformGaussianDivision

/-! A degree-uniform estimate for the projected derivative on the actual
ideal subspaces in the Drury–Arveson Hilbert blocks. -/
noncomputable section
namespace AD470.DAGrade

theorem uniform_defect {d : ℕ} (hd : 0 < d) (I : Ideal (Poly d)) (hproper : I ≠ ⊤) (hI : Graded I) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (i : Fin d) (v : idealBlock I (n+1)),
      ‖(quotientBlock I n).orthogonalProjection (back i n v.val)‖^2 ≤
        K / ((n:ℝ)+1) * ‖v.val‖^2 :=
  back_defect I hI (CechLift.uniform_division d hd I hproper hI)

end AD470.DAGrade
