import AD470.CechLiftRows
import AD470.GluedDivision

/-! The actual partition fields satisfy the weak equations on the full
finite sequence. The single remaining analytic input in this interface is
their norm estimate. -/
noncomputable section
namespace AD470.CechLift
open SolverEnergy
variable {d : ℕ} {I : Ideal (Poly d)} {T : Tower I} {η : ℝ}

/-- Extend the d+1 partition fields by zero after the top exterior degree. -/
theorem partition_input {p : Poly d} (G : LatticeFamily T η d p) (hη : 0 < η)
    (hr : ∀ n ≤ d, 10*η < (T.radius n).val) (M : ℕ → ℝ)
    (hM : ∀ n (hn : n ≤ d), Finite I T.L n (glued G hη n hn) ∧
      MovingSolver.norm I T.L n (glued G hη n hn) ≤ M n * Real.sqrt (fockSq p)) :
    Nonempty (GluedDivision.Input I T.L M p) := by
  let a (n : ℕ) : MovingSolver.Fields I T.L n := if h : n ≤ d then glued G hη n h else 0
  have ha (n) (hn : n ≤ d) : a n = glued G hη n hn := dif_pos hn
  refine ⟨⟨a,?_,?_,?_,?_,?_⟩⟩
  · intro n hn
    rw [ha n hn]
    exact (hM n hn).1
  · intro n hn
    rw [ha n hn]
    exact glued_pure G hη n hn
  · intro n hn
    rw [ha n hn.le,ha (n+1) hn]
    exact glued_row G hη n hn (hr n hn.le) (hr (n+1) hn)
  · intro n hn
    rw [ha n hn]
    exact (hM n hn).2
  · intro x
    rw [ha 0 (Nat.zero_le _)]
    exact glued_seed G hη (hr 0 (Nat.zero_le _)) x

end AD470.CechLift
