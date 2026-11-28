import AD470.GlobalDescent

/-! Extracting the individual weak Cauchy–Riemann equations from the
zero-degree coefficient of an exterior form. -/
noncomputable section
open MeasureTheory
namespace AD470.VacuumLift
open ExteriorHomotopy WeakDolbeault FormRows

def vacuum (d : ℕ) : Fin d → Bool := fun _ => false

def singleton : (d : ℕ) → Fin d → Fin d → Bool
  | 0, j => Fin.elim0 j
  | d+1, j => Fin.cases (Fin.cons true (vacuum d))
      (fun i => Fin.cons false (singleton d i)) j

private theorem cons_vacuum (d : ℕ) : Fin.cons false (vacuum d) = vacuum (d+1) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private theorem row_vacuum {X : Type*} [AddCommGroup X] (d : ℕ) (u : Form X d) (j : Fin d) :
    row d (vacuum d) u j = 0 := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d ih =>
    refine Fin.cases rfl (fun i => ?_) j
    exact ih (part false u) i

theorem row_singleton {X : Type*} [AddCommGroup X] (d : ℕ) (u : Form X d) (j i : Fin d) :
    row d (singleton d j) u i = if i = j then u (vacuum d) else 0 := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    induction j using Fin.cases <;> induction i using Fin.cases <;>
      simp [singleton,row,part,cons_vacuum,row_vacuum,ih,Fin.tail_cons,Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero _)]

theorem weakPartial_vacuum {d s : ℕ} (u : FormClosure.Fields d s) (h : WeakD u 0)
    (a : Fin s) (j : Fin d) :
    WeakPartial (ProductKernel.flat d) j (fun x => u (vacuum d) x a) 0 := by
  intro φ hφ hcomp
  have he := h (singleton d j) a φ hφ hcomp
  rw [Finset.sum_eq_single j] at he
  · simpa only [row_singleton,if_pos rfl] using he
  · intro i _ hij
    simp [row_singleton,hij]
  · simp

end AD470.VacuumLift
