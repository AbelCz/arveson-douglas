import AD470.CechFormsCalculus

/-! The signed derivative of a partition factor in physical coordinates. -/
noncomputable section
open scoped BigOperators ContDiff
namespace AD470.CechFactorDerivative
open CechFormsCalculus CechForms CechFormsWeights ExteriorHomotopy FormRows WeakDolbeault LatticeCover
variable {d : ℕ} {η : ℝ}

private def weightF (hη : 0 < η) (a : Index d) : S d := ⟨χ hη a,smooth hη a⟩
private def forget : S d →+ (Space d → ℂ) := (alg d).val.toAddMonoidHom

private theorem product_rule (f : S d) (u : Form (S d) d) (hu : differential d D u = 0) :
    differential d D (fun b => f*u b) = wedge (fun j => D j f) u := by
  funext b
  have hr (j : Fin d) : row d b (fun b => f*u b) j = f*row d b u j :=
    row_map (AddMonoidHom.mulLeft f) d b u j
  have hz := congrFun hu b
  rw [differential_eq_row] at hz ⊢
  simp_rw [hr,D_mul]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,hz]
  simp [wedge]

private def lifted (hη : 0 < η) : (n : ℕ) → CechLift.Tuple (Index d) n → Form (S d) d
  | 0, _ => scalar d
  | n+1,t => wedge (fun j => D j (weightF hη (t 0))) (lifted hη n (Fin.tail t))

private theorem lifted_value (hη : 0 < η) (n) (t : CechLift.Tuple (Index d) n) :
    (fun b => forget (lifted hη n t b)) = blade hη n t := by
  induction n with
  | zero =>
    funext b
    simp only [lifted,blade,scalar]
    split <;> rfl
  | succ n ih =>
    funext b
    change forget (∑ j, (D j (weightF hη (t 0))) * row d b (lifted hη n (Fin.tail t)) j) =
      ∑ j, dx hη (t 0) j * row d b (blade hη n (Fin.tail t)) j
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change dx hη (t 0) j * forget (row d b (lifted hη n (Fin.tail t)) j) = _
    rw [← row_map,ih]

private theorem lifted_closed (hη : 0 < η) (n) (t : CechLift.Tuple (Index d) n) :
    differential d D (lifted hη n t) = 0 := by
  induction n with
  | zero =>
    funext b
    rw [differential_eq_row]
    apply Finset.sum_eq_zero
    intro j _
    have h1 : D j (1 : S d) = 0 := by
      apply Subtype.ext
      funext x
      change dbarCoord j (fun _ : Space d => (1:ℂ)) x = 0
      simp [dbarCoord]
    rcases row_cases d b (lifted hη 0 t) j with hz|⟨e,he|he⟩
    · rw [hz,map_zero]
    · rw [he]; simp only [lifted,scalar]; split <;> simp [h1]
    · rw [he,map_neg]; simp only [lifted,scalar]; split <;> simp [h1]
  | succ n ih =>
    rw [lifted,← product_rule _ _ (ih (Fin.tail t))]
    exact square_zero d D D_commute _

theorem derivative_factor (hη : 0 < η) (n : ℕ) (t : CechLift.Tuple (Index d) (n+1))
    (b : Fin d → Bool) (x : Space d) :
    (∑ j, dbarCoord j (row d b (fun e => factor hη n t e) j) x) =
        blade hη (n+1) t b x := by
  let u := lifted hη n (Fin.tail t)
  let f := weightF hη (t 0)
  let v := fun e => f*u e
  have hv : (fun e => forget (v e)) = fun e => factor hη n t e := by
    funext e
    change χ hη (t 0) * forget (lifted hη n (Fin.tail t) e) = _
    rw [show forget (lifted hη n (Fin.tail t) e) = _ from congrFun (lifted_value hη n (Fin.tail t)) e]
    rfl
  have h := congrFun (product_rule f u (lifted_closed hη n (Fin.tail t))) b
  change differential d D v b = lifted hη (n+1) t b at h
  rw [differential_eq_row] at h
  have h' := congrArg forget h
  rw [map_sum] at h'
  have hj (j) : forget (D j (row d b v j)) = dbarCoord j (row d b (fun e => factor hη n t e) j) := by
    change dbarCoord j (forget (row d b v j)) = _
    rw [← row_map,hv]
  simp_rw [hj] at h'
  simpa only [Finset.sum_apply] using congrFun (h'.trans (congrFun (lifted_value hη (n+1) t) b)) x

end AD470.CechFactorDerivative
