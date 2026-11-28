import AD470.CechFormsWeights
import AD470.CechLiftFaces
import AD470.FormRows

/-! The concrete exterior coefficients of the ordered partition expression.
The exterior signs are the same signed rows as in the weak solver. -/
noncomputable section
open Function Set Complex Filter
open scoped BigOperators ContDiff Topology
namespace AD470.CechForms
open WeakDolbeault ExteriorHomotopy FormRows CechFormsWeights LatticeCover
variable {d : ℕ} {η : ℝ}

def wedge {R : Type*} [CommRing R] (v : Fin d → R) (u : Form R d) : Form R d :=
  fun b => ∑ j, v j * row d b u j

def scalar {R : Type*} [CommRing R] (d : ℕ) : Form R d :=
  fun b => if ExteriorHomotopy.weight b = 0 then 1 else 0

def blade (hη : 0 < η) : (n : ℕ) → CechLift.Tuple (Index d) n → Form (Space d → ℂ) d
  | 0, _ => scalar d
  | n+1,t => wedge (dx hη (t 0)) (blade hη n (Fin.tail t))

def factor (hη : 0 < η) (n : ℕ) (t : CechLift.Tuple (Index d) (n+1)) (b : Fin d → Bool) (x : Space d) : ℂ :=
  χ hη (t 0) x * blade hη n (Fin.tail t) b x

private theorem blade_smooth (hη : 0 < η) (n : ℕ) (t : CechLift.Tuple (Index d) n) (b) :
    ContDiff ℝ ∞ (blade hη n t b) := by
  induction n generalizing b with
  | zero => simp only [blade,scalar]; split <;> exact contDiff_const
  | succ n ih =>
    rw [show blade hη (n+1) t b = (fun x => ∑ j, dx hη (t 0) j x * row d b (blade hη n (Fin.tail t)) j x) by funext x; simp [blade,wedge,Finset.sum_apply]]
    apply ContDiff.sum
    intro j _
    apply (smooth_dx hη (t 0) j).mul
    rcases row_cases d b (blade hη n (Fin.tail t)) j with hz|⟨c,h|h⟩
    · rw [hz]; exact contDiff_const
    · rw [h]; exact ih _ _
    · rw [h]; exact (ih _ _).neg

theorem factor_smooth (hη : 0 < η) (n : ℕ) (t : CechLift.Tuple (Index d) (n+1)) (b) :
    ContDiff ℝ ∞ (factor hη n t b) := (smooth hη (t 0)).mul (blade_smooth hη _ _ _)

private theorem blade_zero (hη : 0 < η) (n : ℕ) (t : CechLift.Tuple (Index d) n) (b) (x : Space d)
    (j : Fin n) (hx : x ∉ region η (t j)) : blade hη n t b x = 0 := by
  induction n generalizing b with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [blade,wedge,Finset.sum_apply,Pi.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    refine Fin.cases (motive := fun j => x ∉ region η (t j) → _) (fun hj => ?_) (fun j hj => ?_) j hx
    · have he := image_eq_zero_of_nmem_tsupport (fun h => hj (dx_support hη (t 0) l h))
      rw [he,zero_mul]
    · rcases row_cases d b (blade hη n (Fin.tail t)) l with hz|⟨c,h|h⟩
      · simp [hz]
      · simp [h,ih (Fin.tail t) c j hj]
      · simp [h,ih (Fin.tail t) c j hj]

theorem factor_support (hη : 0 < η) (n : ℕ) (t : CechLift.Tuple (Index d) (n+1)) (b) :
    tsupport (factor hη n t b) ⊆ {x | ∀ i, dist (physical x) (LatticePartition.node η (t i)) ≤ 3*η/4} := by
  intro x hx i
  have hsub : tsupport (factor hη n t b) ⊆ region η (t i) := by
    apply closure_minimal _ (region_closed η (t i))
    intro y hy
    by_contra hn
    apply hy
    refine Fin.cases (motive := fun j => y ∉ region η (t j) → _) (fun hj => ?_) (fun j hj => ?_) i hn
    · exact mul_eq_zero_of_left (image_eq_zero_of_nmem_tsupport (fun h => hj (χ_support hη (t 0) h))) _
    · exact mul_eq_zero_of_right _ (blade_zero hη n (Fin.tail t) b y j hj)
  exact hsub hx

private theorem row_pure {X : Type*} [AddCommGroup X] (k : ℕ) (u : Form X k) (p : ℕ) (hu : Pure u p)
    (t : Fin k → Bool) (j : Fin k) (ht : ExteriorHomotopy.weight t ≠ p+1) : row k t u j = 0 := by
  induction k generalizing p with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    have hw := weight_cons (t 0) (Fin.tail t)
    rw [Fin.cons_self_tail] at hw
    have h0 : Pure (part false u) p := fun b hb => hu (Fin.cons false b) (by simpa [weight_cons] using hb)
    refine Fin.cases ?_ (fun i => ?_) j
    · cases h : t 0 <;> simp only [row,Fin.cases_zero,h,Bool.false_eq_true,↓reduceIte]
      apply h0
      simp only [h,if_true] at hw; omega
    · cases h : t 0
      · simp only [row,Fin.cases_succ,h,Bool.false_eq_true,↓reduceIte]
        apply ih _ _ h0 _ _ 
        simp only [h,Bool.false_eq_true,↓reduceIte,zero_add] at hw; omega
      · simp only [row,Fin.cases_succ,h,↓reduceIte,neg_eq_zero]
        cases p with
        | zero =>
          have hh : part true u = 0 := funext fun b => hu (Fin.cons true b) (by simp [weight_cons])
          rcases row_cases k (Fin.tail t) (part true u) i with hz|⟨b,hp|hp⟩ <;> simp_all
        | succ p =>
          apply ih (part true u) p (fun b hb => hu (Fin.cons true b) (by simp [weight_cons]; omega))
          simp only [h,if_true] at hw; omega

theorem blade_pure (hη : 0 < η) (n : ℕ) (t : CechLift.Tuple (Index d) n) : Pure (blade hη n t) n := by
  induction n with
  | zero => intro b hb; simp [blade,scalar,hb]
  | succ n ih =>
    intro b hb
    unfold blade wedge
    apply Finset.sum_eq_zero
    intro j _
    rw [row_pure d _ n (ih (Fin.tail t)) b j hb,mul_zero]

theorem factor_pure (hη : 0 < η) (n : ℕ) (t : CechLift.Tuple (Index d) (n+1)) (b)
    (hb : ExteriorHomotopy.weight b ≠ n) : factor hη n t b = 0 := by
  funext x
  simp [factor,blade_pure hη n (Fin.tail t) b hb]

theorem factor_bound (d : ℕ) (hη : 0 < η) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ)
    (t : CechLift.Tuple (Index d) (n+1)) (b) (x : Space d), ‖factor hη n t b x‖ ≤ B^n := by
  obtain ⟨A,hA,hv⟩ := dx_bound d hη
  let B := (d:ℝ)*A
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) hA
  have hblade (n : ℕ) (t : CechLift.Tuple (Index d) n) (b) (x : Space d) : ‖blade hη n t b x‖ ≤ B^n := by
    induction n generalizing b with
    | zero => simp only [blade,scalar,pow_zero]; split <;> simp
    | succ n ih =>
      simp only [blade,wedge,Finset.sum_apply,Pi.mul_apply]
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ _ : Fin d, A*B^n := by
          apply Finset.sum_le_sum
          intro j _
          rw [norm_mul]
          apply mul_le_mul (hv _ _ _) _ (norm_nonneg _) hA
          rcases row_cases d b (blade hη n (Fin.tail t)) j with hz|⟨c,h|h⟩
          · simp only [hz,Pi.zero_apply,norm_zero]; exact pow_nonneg hB _
          · rw [h]; exact ih _ _
          · simp only [h,Pi.neg_apply,norm_neg]; exact ih _ _
        _ = B^(n+1) := by simp [B,pow_succ]; ring
  exact ⟨B,hB,fun n t b x => by
    rw [factor,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ_norm hη _ _)).trans (hblade ..)⟩

end AD470.CechForms
