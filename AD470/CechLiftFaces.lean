import AD470.CechLiftTower

/-! Typed Čech coboundaries and estimates on a common ball. The recursion
deletes one index at a time and keeps the order of all remaining indices. -/
noncomputable section
open Metric
namespace AD470.CechLift
open FixedComplex GaussianTwist
variable {ι M Y : Type*} [AddCommGroup M] [AddCommGroup Y]
abbrev Tuple (ι : Type*) (n : ℕ) := Fin n → ι

def Within {n l : ℕ} (w : Tuple ι n) (t : Tuple ι l) : Prop := ∀ i, ∃ j, w i = t j

theorem within_trans {m n l : ℕ} {v : Tuple ι m} {w : Tuple ι n} {t : Tuple ι l}
    (hv : Within v w) (hw : Within w t) : Within v t := by
  intro i
  obtain ⟨j,hj⟩ := hv i
  obtain ⟨a,ha⟩ := hw j
  exact ⟨a,hj.trans ha⟩

theorem tail_within {n : ℕ} (t : Tuple ι (n+1)) : Within (Fin.tail t) t := fun i => ⟨i.succ,rfl⟩

theorem cons_within {n l : ℕ} (t : Tuple ι (l+1)) {w : Tuple ι n} (h : Within w (Fin.tail t)) :
    Within (Fin.cons (t 0) w) t := by
  intro i
  refine i.cases ⟨0,rfl⟩ (fun j => ?_)
  obtain ⟨a,ha⟩ := h j
  exact ⟨a.succ,ha⟩

def delta : (n : ℕ) → (Tuple ι n → M) → Tuple ι (n+1) → M
  | 0, c, _ => c Fin.elim0
  | n+1,c,t => c (Fin.tail t) - delta n (fun w => c (Fin.cons (t 0) w)) (Fin.tail t)

theorem delta_map (A : M →+ Y) (n : ℕ) (c : Tuple ι n → M) (t : Tuple ι (n+1)) :
    delta n (fun w => A (c w)) t = A (delta n c t) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [delta,delta,map_sub,ih]

theorem delta_sub (n : ℕ) (c g : Tuple ι n → M) (t : Tuple ι (n+1)) :
    delta n (fun w => c w - g w) t = delta n c t - delta n g t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [delta,ih (fun w => c (Fin.cons (t 0) w)) (fun w => g (Fin.cons (t 0) w))]
    abel

theorem delta_squared (n : ℕ) (c : Tuple ι n → M) (t : Tuple ι (n+2)) :
    delta (n+1) (delta n c) t = 0 := by
  induction n with
  | zero => simp [delta]
  | succ n ih =>
    simp only [delta,Fin.tail_cons,Fin.cons_zero]
    change _ - delta (n+1) (fun w => c w - delta n (fun e => c (Fin.cons (t 0) e)) w) _ = 0
    rw [delta_sub,ih,sub_zero]
    exact sub_self _

theorem delta_congr {n : ℕ} (c g : Tuple ι n → M) (t : Tuple ι (n+1))
    (h : ∀ w, Within w t → c w=g w) : delta n c t = delta n g t := by
  induction n with
  | zero => exact h _ (fun i => Fin.elim0 i)
  | succ n ih =>
    rw [delta,delta,h _ (tail_within _)]
    congr 1
    exact ih _ _ _ (fun w hw => h _ (cons_within _ hw))

/-- Any subadditive symmetric size function bounds an alternating deletion
sum by the number of its faces times their common bound. -/
theorem delta_size (N : M → ℝ) (hsub : ∀ a b, N (a-b) ≤ N a + N b)
    {n : ℕ} (c : Tuple ι n → M) (t : Tuple ι (n+1)) (B : ℝ)
    (h : ∀ w, Within w t → N (c w) ≤ B) : N (delta n c t) ≤ (n+1 : ℕ)*B := by
  induction n with
  | zero => simpa [delta] using h Fin.elim0 (fun i => Fin.elim0 i)
  | succ n ih =>
    rw [delta]
    apply (hsub ..).trans
    have h' := ih (fun w => c (Fin.cons (t 0) w)) (Fin.tail t)
      (fun w hw => h _ (cons_within _ hw))
    have ht := h _ (tail_within t)
    push_cast at *
    linarith

theorem delta_holomorphic {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] {n : ℕ} (c : Tuple ι n → X → Z)
    (t : Tuple ι (n+1)) (S : Set X)
    (h : ∀ w, Within w t → DifferentiableOn ℂ (c w) S) :
    DifferentiableOn ℂ (delta n c t) S := by
  induction n with
  | zero => exact h _ (fun i => Fin.elim0 i)
  | succ n ih =>
    apply (h _ (tail_within t)).sub
    exact ih _ _ (fun w hw => h _ (cons_within _ hw))

def atPoint {X Z : Type*} [AddCommGroup Z] (z : X) : (X → Z) →+ Z where
  toFun f := f z
  map_zero' := rfl
  map_add' _ _ := rfl

theorem delta_value {X Z : Type*} [AddCommGroup Z] {n : ℕ} (c : Tuple ι n → X → Z)
    (t : Tuple ι (n+1)) (z : X) : delta n c t z = delta n (fun w => c w z) t :=
  (delta_map (atPoint z) n c t).symm

theorem size_sub {d : ℕ} (I : Ideal (Poly d)) (L n : ℕ) (z : E d) (u v : V I L n) :
    size I L n z (u-v) ≤ size I L n z u + size I L n z v := by
  unfold size fiber
  simp only [← FrozenIsometry.change_norm,map_sub]
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_sub_le ..) (Real.exp_pos _).le

def imageHom {d : ℕ} (I : Ideal (Poly d)) (L n : ℕ) (z : E d) :
    V I L n →+ (Fin (sequence I L n).target → ℂ) where
  toFun := image I L n z
  map_zero' := Matrix.mulVec_zero _
  map_add' := Matrix.mulVec_add _

end AD470.CechLift
