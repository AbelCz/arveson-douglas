import AD470.CechForms

/-! Finite ordered Čech contraction with the physical exterior coefficients. -/
noncomputable section
open Complex Function
open scoped BigOperators
namespace AD470.CechFormsHorizontal
open WeakDolbeault ExteriorHomotopy FormRows CechFormsWeights CechForms LatticeCover
variable {d : ℕ} {η : ℝ}

private def times (c : ℂ) : ℂ →+ ℂ := (LinearMap.lsmul ℂ ℂ c).toAddMonoidHom

def exterior (v : Fin d → ℂ) : Module.End ℂ (Form ℂ d) where
  toFun := wedge v
  map_add' u w := by
    have he (a : Form ℂ d) : wedge v a = differential d (fun j => times (v j)) a := by
      funext b
      rw [differential_eq_row]
      rfl
    rw [he,he,he,differential_add]
  map_smul' c u := by
    funext b
    change (∑ j, v j * row d b (fun b => c*u b) j) = c * ∑ j, v j * row d b u j
    have hr (j) : row d b (fun b => c*u b) j = c * row d b u j := row_map (times c) d b u j
    simp_rw [hr,Finset.mul_sum,mul_left_comm (v _) c]

def fiber (x : Space d) (u : Form (Space d → ℂ) d) : Form ℂ d := fun b => u b x

theorem exterior_fiber (hη : 0 < η) (a : Index d) (u : Form (Space d → ℂ) d) (x : Space d) :
    exterior (fun j => dx hη a j x) (fiber x u) = fiber x (wedge (dx hη a) u) := by
  funext b
  let ev : (Space d → ℂ) →+ ℂ := { toFun := fun f => f x, map_add' := fun _ _ => rfl, map_zero' := rfl }
  have hr j : row d b (fiber x u) j = row d b u j x := row_map ev d b u j
  simp only [fiber,exterior,LinearMap.coe_mk,AddHom.coe_mk,wedge,Finset.sum_apply,Pi.mul_apply] at *
  simp_rw [hr]

theorem sum_actions (hη : 0 < η) (x : Space d) (u : Form ℂ d) :
    ∑ a : active η x, exterior (fun j => dx hη a j x) u = 0 := by
  funext b
  simp only [Finset.sum_apply,exterior,LinearMap.coe_mk,AddHom.coe_mk,wedge,Pi.zero_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.sum_mul,Finset.sum_coe_sort (active η x) (fun a => dx hη a j x),dx_sum,zero_mul]

section Finite
variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]

def fold (A : ι → Module.End ℂ V) : (n : ℕ) → (CechLift.Tuple ι n → V) → V
  | 0,c => c Fin.elim0
  | n+1,c => ∑ i, A i (fold A n (fun t => c (Fin.cons i t)))

theorem fold_sub (A : ι → Module.End ℂ V) (n : ℕ) (c e : CechLift.Tuple ι n → V) :
    fold A n (fun t => c t - e t) = fold A n c - fold A n e := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fold,ih,map_sub,Finset.sum_sub_distrib]

theorem fold_delta (A : ι → Module.End ℂ V) (hA : ∀ v, ∑ i, A i v = 0) (n : ℕ)
    (c : CechLift.Tuple ι n → V) : fold A (n+1) (CechLift.delta n c) = 0 := by
  induction n with
  | zero => exact hA _
  | succ n ih =>
    simp only [fold,CechLift.delta,Fin.tail_cons,Fin.cons_zero]
    change (∑ i, A i (fold A (n+1) (fun t => c t - CechLift.delta n (fun w => c (Fin.cons i w)) t))) = 0
    simp_rw [fold_sub,ih,sub_zero]
    exact hA _

/-- Omission of the leading vertex gives the surviving term. Every other
omission contracts a zero sum of the physical dbar weights. -/
theorem horizontal_fold (A : ι → Module.End ℂ V) (χ : ι → ℂ) (hA : ∀ v, ∑ i, A i v = 0)
    (hχ : ∑ i, χ i = 1) (n : ℕ) (c : CechLift.Tuple ι n → V) :
    (∑ i, χ i • fold A n (fun t => CechLift.delta n c (Fin.cons i t))) = fold A n c := by
  cases n with
  | zero => simp only [fold,CechLift.delta,← Finset.sum_smul,hχ,one_smul]
  | succ n =>
    simp_rw [show ∀ i, (fun t => CechLift.delta (n+1) c (Fin.cons i t)) =
      (fun t => c t - CechLift.delta n (fun w => c (Fin.cons i w)) t) from fun i => by
        funext t; simp [CechLift.delta]]
    simp_rw [fold_sub,fold_delta A hA,sub_zero]
    rw [← Finset.sum_smul,hχ,one_smul]

end Finite

private theorem tuple_sum {ι V : Type*} [Fintype ι] [AddCommMonoid V] (n : ℕ)
    (f : CechLift.Tuple ι (n+1) → V) :
    ∑ t, f t = ∑ a, ∑ u : CechLift.Tuple ι n, f (Fin.cons a u) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ι)).sum_comp f,Fintype.sum_prod_type]
  rfl

theorem fold_expand (hη : 0 < η) (x : Space d) {ι : Type*} [Fintype ι] (idx : ι → Index d)
    (n : ℕ) (c : CechLift.Tuple ι n → ℂ) :
    fold (fun a => exterior (fun j => dx hη (idx a) j x)) n (fun t => c t • scalar d) =
      ∑ t : CechLift.Tuple ι n, c t • fiber x (blade hη n (idx ∘ t)) := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique,fold,show (Fin.elim0 : Fin 0 → ι) = default from Subsingleton.elim ..]
    congr 1
    funext b; simp only [fiber,blade,scalar]; split <;> rfl
  | succ n ih =>
    rw [fold,tuple_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [ih]
    simp only [map_sum,map_smul,exterior_fiber]
    rfl

/-- The full finite ordered physical partition contraction against a coboundary
equals the contraction with all factors differentiated. -/
theorem horizontal (hη : 0 < η) (x : Space d) (n : ℕ)
    (c : CechLift.Tuple (active η x) n → ℂ) (b : Fin d → Bool) :
    (∑ t : CechLift.Tuple (active η x) (n+1),
      factor hη n (fun i => (t i : Index d)) b x * CechLift.delta n c t) =
      ∑ t : CechLift.Tuple (active η x) n, blade hη n (fun i => (t i : Index d)) b x * c t := by
  let ι := ↥(active η x)
  let idx : ι → Index d := Subtype.val
  let embed : ℂ →+ Form ℂ d := {
    toFun := fun z => z • scalar d
    map_add' := fun _ _ => add_smul ..
    map_zero' := zero_smul .. }
  have he := horizontal_fold (fun a : ι => exterior (fun j => dx hη (idx a) j x))
    (fun a => χ hη (idx a) x) (sum_actions hη x)
    ((Finset.sum_coe_sort (active η x) (fun a => χ hη a x)).trans (χ_sum_local hη x).eq_of_nhds)
    n (fun t => embed (c t))
  have hemb t : CechLift.delta n (fun t => embed (c t)) t = CechLift.delta n c t • scalar d :=
    CechLift.delta_map embed n c t
  rw [show CechLift.delta n (fun t => embed (c t)) = (fun t => CechLift.delta n c t • scalar d) from funext hemb] at he
  change _ = fold _ n (fun t => c t • scalar d) at he
  simp_rw [fold_expand hη x idx] at he
  have hright := congrFun (fold_expand hη x idx n c) b
  have hb := (congrFun he b).trans hright
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,fiber,Finset.mul_sum] at hb
  rw [tuple_sum]
  simpa only [factor,Fin.cons_zero,Fin.tail_cons,Function.comp_def,Fin.tail_def,Fin.cons_succ,
    mul_comm,mul_left_comm,mul_assoc,idx] using hb

end AD470.CechFormsHorizontal
