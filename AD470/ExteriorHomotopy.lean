import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

/-! Ordered components of forms, split into components without or with the
first coordinate. In the second part the first differential is wedged at
the front. The recursive sign is the exterior sign from this convention. -/
namespace AD470.ExteriorHomotopy
open scoped BigOperators
abbrev Form (X : Type*) (k : ℕ) := (Fin k → Bool) → X
variable {X : Type*} {k : ℕ}

def part (b : Bool) (u : Form X (k+1)) : Form X k := fun t => u (Fin.cons b t)
def pair (u v : Form X k) : Form X (k+1) := fun t => if t 0 then v (Fin.tail t) else u (Fin.tail t)
@[simp] theorem part_pair₀ (u v : Form X k) : part false (pair u v) = u := by funext t; simp [part,pair]
@[simp] theorem part_pair₁ (u v : Form X k) : part true (pair u v) = v := by funext t; simp [part,pair]

theorem part_ext {u v : Form X (k+1)} (h₀ : part false u = part false v)
    (h₁ : part true u = part true v) : u=v := by
  funext t
  have he : Fin.cons (t 0) (Fin.tail t) = t := Fin.cons_self_tail t
  cases h : t 0
  · rw [h] at he
    simpa only [part,he] using congrFun h₀ (Fin.tail t)
  · rw [h] at he
    simpa only [part,he] using congrFun h₁ (Fin.tail t)

variable [AddCommGroup X]

def lift (A : X →+ X) (u : Form X k) : Form X k := fun i => A (u i)
@[simp] theorem part_lift (A : X →+ X) (u : Form X (k+1)) (b) :
    part b (lift A u) = lift A (part b u) := rfl
@[simp] theorem part_add (u v : Form X (k+1)) (b) : part b (u+v) = part b u + part b v := rfl
@[simp] theorem part_sub (u v : Form X (k+1)) (b) : part b (u-v) = part b u - part b v := rfl
@[simp] theorem part_zero (b) : part b (0 : Form X (k+1)) = 0 := rfl
@[simp] theorem lift_add (A : X →+ X) (u v : Form X k) : lift A (u+v) = lift A u + lift A v :=
  funext fun _ => map_add .. 
@[simp] theorem lift_sub (A : X →+ X) (u v : Form X k) : lift A (u-v) = lift A u - lift A v :=
  funext fun _ => map_sub .. 
@[simp] theorem lift_zero (A : X →+ X) : lift A (0 : Form X k) = 0 := funext fun _ => map_zero _

def differential : (k : ℕ) → (Fin k → X →+ X) → Form X k → Form X k
  | 0, _, _ => 0
  | k+1, D, u =>
    let d := differential k (Fin.tail D)
    pair (d (part false u)) (lift (D 0) (part false u) - d (part true u))

def projection : (k : ℕ) → (Fin k → X →+ X) → Form X k → Form X k
  | 0, _, u => u
  | k+1,P,u => pair (lift (P 0) (projection k (Fin.tail P) (part false u))) 0

def homotopy : (k : ℕ) → (Fin k → X →+ X) → (Fin k → X →+ X) → Form X k → Form X k
  | 0,_,_,_ => 0
  | k+1,C,P,u =>
    pair (lift (C 0) (part true u) + lift (P 0) (homotopy k (Fin.tail C) (Fin.tail P) (part false u))) 0

@[simp] theorem differential_zero (D : Fin k → X →+ X) : differential k D 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => apply part_ext <;> simp [differential,ih]

theorem differential_add (D : Fin k → X →+ X) (u v : Form X k) :
    differential k D (u+v) = differential k D u + differential k D v := by
  induction k with
  | zero => simp [differential]
  | succ k ih =>
    apply part_ext <;> simp only [differential,part_add,part_pair₀,part_pair₁,ih,lift_add]
    abel

theorem differential_commutes (D : Fin k → X →+ X) (A : X →+ X)
    (h : ∀ i x, D i (A x) = A (D i x)) (u : Form X k) :
    differential k D (lift A u) = lift A (differential k D u) := by
  induction k with
  | zero => simp [differential]
  | succ k ih =>
    have ht (v : Form X k) := ih (Fin.tail D) (fun i => h i.succ) v
    have he (v : Form X k) : lift (D 0) (lift A v) = lift A (lift (D 0) v) :=
      funext fun t => h 0 _
    apply part_ext <;> simp only [differential,part_pair₀,part_pair₁,part_lift,ht,he,lift_sub]

theorem homotopy_identity (D C P : Fin k → X →+ X)
    (hDC : ∀ i x, D i (C i x) = x) (hCD : ∀ i x, C i (D i x) = x-P i x)
    (hC : ∀ i j, i ≠ j → ∀ x, D i (C j x) = C j (D i x))
    (hP : ∀ i j, i ≠ j → ∀ x, D i (P j x) = P j (D i x)) (u : Form X k) :
    differential k D (homotopy k C P u) + homotopy k C P (differential k D u) = u - projection k P u := by
  induction k with
  | zero => simp [homotopy,differential,projection]
  | succ k ih =>
    let z := part false u
    let v := part true u
    let dt := differential k (Fin.tail D)
    let H := homotopy k (Fin.tail C) (Fin.tail P)
    let pr := projection k (Fin.tail P)
    have hind : dt (H z) + H (dt z) = z - pr z :=
      ih _ _ _ (fun i => hDC i.succ) (fun i => hCD i.succ)
        (fun i j hij => hC i.succ j.succ (Fin.succ_injective _ |>.ne hij))
        (fun i j hij => hP i.succ j.succ (Fin.succ_injective _ |>.ne hij)) z
    have hc (w : Form X k) : dt (lift (C 0) w) = lift (C 0) (dt w) :=
      differential_commutes (Fin.tail D) _ (fun i => hC i.succ 0 (Fin.succ_ne_zero i)) w
    have hp (w : Form X k) : dt (lift (P 0) w) = lift (P 0) (dt w) :=
      differential_commutes (Fin.tail D) _ (fun i => hP i.succ 0 (Fin.succ_ne_zero i)) w
    have dP0 (x : X) : D 0 (P 0 x) = 0 := by
      have h := congrArg (D 0) (hCD 0 x)
      rw [hDC,map_sub] at h
      exact (sub_eq_self.mp h.symm)
    apply part_ext
    · simp only [differential,homotopy,projection,part_add,part_sub,part_pair₀,part_pair₁]
      change dt (lift (C 0) v + lift (P 0) (H z)) +
        (lift (C 0) (lift (D 0) z - dt v) + lift (P 0) (H (dt z))) = z - lift (P 0) (pr z)
      have hadd : dt (lift (C 0) v + lift (P 0) (H z)) = dt (lift (C 0) v) + dt (lift (P 0) (H z)) := differential_add ..
      rw [hadd,hc,hp,lift_sub]
      have hcd : lift (C 0) (lift (D 0) z) = z - lift (P 0) z := funext fun i => hCD 0 _
      have hs := congrArg (lift (P 0)) hind
      rw [lift_add,lift_sub] at hs
      rw [hcd]
      calc
        _ = z - lift (P 0) z + (lift (P 0) (dt (H z)) + lift (P 0) (H (dt z))) := by abel
        _ = _ := by rw [hs]; abel
    · simp only [differential,homotopy,projection,part_add,part_sub,part_pair₀,part_pair₁,
        differential_zero,sub_zero,add_zero,lift_add]
      change lift (D 0) (lift (C 0) v) + lift (D 0) (lift (P 0) (H z)) = v
      funext i
      change D 0 (C 0 _) + D 0 (P 0 _) = _
      rw [hDC,dP0,add_zero]

def weight (t : Fin k → Bool) : ℕ := ∑ i, if t i then 1 else 0
def Pure (u : Form X k) (p : ℕ) : Prop := ∀ t, weight t ≠ p → u t=0

theorem weight_cons (b : Bool) (t : Fin k → Bool) :
    weight (Fin.cons b t) = (if b then 1 else 0) + weight t := by
  unfold weight
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]

theorem projection_annihilates (P : Fin k → X →+ X) (u : Form X k)
    (h : u (fun _ => false) = 0) : projection k P u = 0 := by
  induction k with
  | zero =>
    funext t
    have he : t = fun _ => false := Subsingleton.elim .. 
    simpa [projection,he] using h
  | succ k ih =>
    apply part_ext
    · have he : Fin.cons false (fun _ : Fin k => false) = (fun _ : Fin (k+1) => false) := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      have h0 : part false u (fun _ => false) = 0 := by simpa [part,he] using h
      simp [projection,ih (Fin.tail P) (part false u) h0]
    · simp [projection]

theorem homotopy_lowers (C P : Fin k → X →+ X) (u : Form X k) (p : ℕ)
    (h : Pure u (p+1)) : Pure (homotopy k C P u) p := by
  induction k with
  | zero => intro t _; rfl
  | succ k ih =>
    have h₀ : Pure (part false u) (p+1) := by
      intro t ht
      exact h (Fin.cons false t) (by simpa [weight_cons] using ht)
    have h₁ : Pure (part true u) p := by
      intro t ht
      apply h
      rw [weight_cons]
      simp only [if_true]
      omega
    have hh := ih (Fin.tail C) (Fin.tail P) (part false u) h₀
    intro t ht
    cases hb : t 0 with
    | true => simp [homotopy,pair,hb]
    | false =>
      have he : weight t = weight (Fin.tail t) := by
        calc
          weight t = weight (Fin.cons (t 0) (Fin.tail t)) := by rw [Fin.cons_self_tail]
          _ = _ := by simp [weight_cons,hb]
      have hne : weight (Fin.tail t) ≠ p := he ▸ ht
      simp [homotopy,pair,hb,lift,h₁ _ hne,hh _ hne]

theorem homotopy_zero (C P : Fin k → X →+ X) : homotopy k C P 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => apply part_ext <;> simp [homotopy,ih]

theorem positive_closed_primitive (D C P : Fin k → X →+ X)
    (hDC : ∀ i x, D i (C i x) = x) (hCD : ∀ i x, C i (D i x) = x-P i x)
    (hC : ∀ i j, i ≠ j → ∀ x, D i (C j x) = C j (D i x))
    (hP : ∀ i j, i ≠ j → ∀ x, D i (P j x) = P j (D i x))
    (p : ℕ) (u : Form X k) (hp : Pure u (p+1)) (hclosed : differential k D u = 0) :
    Pure (homotopy k C P u) p ∧ differential k D (homotopy k C P u) = u := by
  have hv := hp (fun _ => false) (by simp [weight])
  have he := homotopy_identity D C P hDC hCD hC hP u
  rw [hclosed,homotopy_zero,add_zero,projection_annihilates P u hv,sub_zero] at he
  exact ⟨homotopy_lowers C P u p hp,he⟩

end AD470.ExteriorHomotopy
