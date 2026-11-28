import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

namespace Problem470

private theorem layers (b a k : ℕ) :
    (b+a).choose (k+1) ≤ b.choose (k+1) + a * (b+a).choose k := by
  induction a with
  | zero => simp
  | succ a ih =>
    let u := (b+a).choose k
    let v := (b+a+1).choose k
    have huv : u ≤ v := Nat.choose_le_succ _ _
    have hprod := Nat.mul_le_mul_left a huv
    change (b+a+1).choose (k+1) ≤ b.choose (k+1) + (a+1)*v
    rw [Nat.choose_succ_succ', Nat.add_mul, Nat.one_mul]
    change u + (b+a).choose (k+1) ≤ _
    change (b+a).choose (k+1) ≤ b.choose (k+1) + a*u at ih
    omega

/-- For rank deficiency h+1, dimension k+1 and free syzygies of degree
    at most a, cutoff j forces full generic rank on every Grassmann limit. -/
theorem full_rank_cutoff (k h a j : ℕ) (ha : a ≤ j)
    (hj : (h+1)*a*(k+1) ≤ j) :
    h * (k+1+j).choose (k+1) < (h+1) * (k+1+(j-a)).choose (k+1) := by
  let top := k+1+j
  let D := top.choose (k+1)
  let E := (k+1+(j-a)).choose (k+1)
  let T := top.choose k
  have htop : k+1+(j-a)+a = top := by dsimp [top]; omega
  have gap := layers (k+1+(j-a)) a k
  rw [htop] at gap
  change D ≤ E+a*T at gap
  have hratio := Nat.choose_succ_right_eq top k
  have hsub : top-k = j+1 := by dsimp [top]; omega
  rw [hsub] at hratio
  change D*(k+1) = T*(j+1) at hratio
  have posT : 0 < T := Nat.choose_pos (by dsimp [top]; omega)
  have ltprod := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le hj) posT
  have saved : ((h+1)*a*T)*(k+1) < D*(k+1) := by
    rw [hratio]
    convert ltprod using 1
    ring
  have saving : (h+1)*a*T < D := Nat.lt_of_mul_lt_mul_right saved
  have tot := Nat.mul_le_mul_left (h+1) gap
  rw [Nat.mul_add, ← Nat.mul_assoc] at tot
  change h*D < (h+1)*E
  rw [Nat.add_mul, Nat.one_mul] at tot
  omega

#print axioms full_rank_cutoff
end Problem470
