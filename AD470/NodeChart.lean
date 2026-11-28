import AD470.KernelMinor
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! A uniformly bounded shear sends the first coordinate axis through a
selected node. Its row bounds control all polynomial substitutions directly,
so preservation of the Gaussian norm by this auxiliary chart is unnecessary. -/

noncomputable section
namespace AD470.NodeChart
open scoped Matrix BigOperators
open Matrix

private def shear {k : ℕ} (a : Fin k → ℂ) : Matrix (Fin (k+1)) (Fin (k+1)) ℂ :=
  Fin.cons (Pi.single 0 1) (fun i => Pi.single i.succ 1 + Pi.single 0 (a i))

private theorem shear_apply {k : ℕ} (a : Fin k → ℂ) (v : Fin (k+1) → ℂ) :
    shear a *ᵥ v = Fin.cons (v 0) (fun i => v i.succ + a i * v 0) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change (Pi.single 0 1) ⬝ᵥ v = v 0
    simp [single_dotProduct]
  · change (Pi.single j.succ 1 + Pi.single 0 (a j)) ⬝ᵥ v = _
    simp [add_dotProduct, single_dotProduct]

private theorem shear_cancel {k : ℕ} (a : Fin k → ℂ) : shear a * shear (-a) = 1 := by
  apply Matrix.ext
  intro i j
  have he : (shear a * shear (-a)) *ᵥ (Pi.single j 1) = Pi.single j 1 := by
    rw [← mulVec_mulVec, shear_apply, shear_apply]
    funext t
    refine Fin.cases ?_ (fun b => ?_) t <;> simp
  have hi := congrFun he i
  change ((shear a * shear (-a)) i) ⬝ᵥ (Pi.single j 1) =
    (Pi.single j 1 : Fin (k+1) → ℂ) i at hi
  rw [dotProduct_single, mul_one] at hi
  simpa only [Matrix.one_apply, Pi.single_apply] using hi

private theorem shear_head {k : ℕ} (a : Fin k → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) :
    ∀ i, ‖shear a i 0‖ ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_)
  · simp [shear]
  · simpa [shear, Pi.single_apply, Fin.succ_ne_zero] using ha i

private theorem shear_tail {k : ℕ} (a : Fin k → ℂ) :
    ∀ i, (∑ l : Fin k, ‖shear a i l.succ‖) ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_)
  · simp [shear, Pi.single_apply, Fin.succ_ne_zero]
  · simp [shear, Pi.single_apply, Fin.succ_ne_zero, apply_ite norm]

private theorem shear_row {k : ℕ} (a : Fin k → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1)
    (i : Fin (k+1)) : (∑ l, ‖shear a i l‖) ≤ 2 := by
  rw [Fin.sum_univ_succ]
  linarith [shear_head a ha i, shear_tail a i]

/-- Forward and inverse matrices together with the distinguished point of
the first coordinate axis. -/
structure Chart {k : ℕ} (z : Fin (k+1) → ℂ) where
  forward : Matrix (Fin (k+1)) (Fin (k+1)) ℂ
  inverse : Matrix (Fin (k+1)) (Fin (k+1)) ℂ
  axisPoint : ℂ
  forward_inverse : forward * inverse = 1
  inverse_forward : inverse * forward = 1
  at_axis : forward *ᵥ (Pi.single 0 axisPoint) = z
  axis_bounded : ‖axisPoint‖ ≤ ∑ i, ‖z i‖
  forward_head : ∀ i, ‖forward i 0‖ ≤ 1
  forward_tail : ∀ i, (∑ l : Fin k, ‖forward i l.succ‖) ≤ 1
  inverse_row : ∀ i, (∑ l, ‖inverse i l‖) ≤ 2

/-- Pick a coordinate of maximal modulus and use the other coordinates
divided by that coordinate as shear parameters. At the origin use zero
parameters. All bounds hold throughout the family of nodes. -/
def chooseChart {k : ℕ} (z : Fin (k+1) → ℂ) : Chart z := by
  classical
  have hex := Finset.exists_max_image Finset.univ (fun i => ‖z i‖) Finset.univ_nonempty
  let p := Classical.choose hex
  have hmax (i) : ‖z i‖ ≤ ‖z p‖ := (Classical.choose_spec hex).2 i (Finset.mem_univ i)
  let e := Equiv.swap (0 : Fin (k+1)) p
  let a (i : Fin k) := z (e i.succ) / z p
  have ha (i) : ‖a i‖ ≤ 1 := by
    rw [show ‖a i‖ = ‖z (e i.succ)‖ / ‖z p‖ by simp [a]]
    exact div_le_one_of_le₀ (hmax _) (norm_nonneg _)
  let M := (shear a).submatrix e id
  let N := (shear (-a)).submatrix id e
  have haxis : shear a *ᵥ Pi.single 0 (z p) = z ∘ e := by
    rw [shear_apply]
    funext i
    refine Fin.cases ?_ (fun t => ?_) i
    · simp [e]
    · by_cases hz : z p = 0
      · have hzt : z (e t.succ) = 0 := norm_eq_zero.mp (le_antisymm (by simpa [hz] using hmax (e t.succ)) (norm_nonneg _))
        simp [Function.comp_def, a, hz, hzt, Pi.single_apply, Fin.succ_ne_zero]
      · simp [Function.comp_def, a, hz, Pi.single_apply, Fin.succ_ne_zero]
  refine ⟨M,N,z p,?_,?_,?_,?_,fun i => shear_head a ha (e i),fun i => shear_tail a (e i),?_⟩
  · have he := Matrix.submatrix_mul_equiv (shear a) (shear (-a)) e (Equiv.refl _) e
    simpa [M,N,shear_cancel] using he
  · have he := Matrix.submatrix_mul_equiv (shear (-a)) (shear a) id e id
    have hc := shear_cancel (-a)
    rw [neg_neg] at hc
    simpa only [M,N,hc,submatrix_id_id] using he
  · funext i
    have h := congrFun haxis (e i)
    simpa [M, e, Function.comp_def] using h
  · exact Finset.single_le_sum (fun i _ => norm_nonneg (z i)) (Finset.mem_univ p)
  · intro i
    change (∑ l, ‖shear (-a) i (e l)‖) ≤ 2
    rw [Equiv.sum_comp e (fun l => ‖shear (-a) i l‖)]
    exact shear_row (-a) (fun t => by simpa using ha t) i

theorem Chart.forward_row {k : ℕ} {z : Fin (k+1) → ℂ} (c : Chart z)
    (i : Fin (k+1)) : (∑ l, ‖c.forward i l‖) ≤ 2 := by
  rw [Fin.sum_univ_succ]
  linarith [c.forward_head i, c.forward_tail i]

/-- On a longitudinal radius R and transverse radius ρ the forward chart
costs at most R+ρ in each coordinate. -/
theorem Chart.scaled_forward {k : ℕ} {z : Fin (k+1) → ℂ} (c : Chart z)
    {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 ≤ ρ) (i : Fin (k+1)) :
    (∑ l, ‖c.forward i l‖ * Fin.cons (α := fun _ => ℝ) R (fun _ : Fin k => ρ) l) ≤ R+ρ := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, ← Finset.sum_mul]
  simpa using add_le_add (mul_le_mul_of_nonneg_right (c.forward_head i) hR)
    (mul_le_mul_of_nonneg_right (c.forward_tail i) hρ)

theorem simplex_axis_bound {k j : ℕ} (β : SimplexSampling.Grid (k+1) j) :
    ‖(chooseChart (SimplexSampling.node (KernelMinor.spacing j) β)).axisPoint‖ ≤ 1/8 :=
  (chooseChart _).axis_bounded.trans (KernelMinor.node_norm_sum_le β)

theorem axisPoint_in_range {k : ℕ} (z : Fin (k+1) → ℂ) :
    (chooseChart z).axisPoint ∈ Set.range z := ⟨_,rfl⟩

theorem simplex_axis_real {k j : ℕ} (β : SimplexSampling.Grid (k+1) j) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1/8 ∧
      (chooseChart (SimplexSampling.node (KernelMinor.spacing j) β)).axisPoint = (t : ℂ) := by
  obtain ⟨i,hi⟩ := axisPoint_in_range (SimplexSampling.node (KernelMinor.spacing j) β)
  let t : ℝ := (8 * ((j:ℝ)+1))⁻¹ * (β.val i).val
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have he : (chooseChart (SimplexSampling.node (KernelMinor.spacing j) β)).axisPoint = (t:ℂ) := by
    rw [← hi]
    simp [SimplexSampling.node, KernelMinor.spacing, t]
  refine ⟨t,ht,?_,he⟩
  simpa [he,Complex.norm_real,Real.norm_of_nonneg ht] using simplex_axis_bound β

/-- The common inverse input radius maps into the unit disk longitudinally
and the radius supplied by induction transversely. -/
theorem Chart.inverse_radius {k : ℕ} {z : Fin (k+1) → ℂ} (c : Chart z)
    {R ρ r' : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hr : 0 < r') :
    let δ := min R (ρ*r')/2
    0 < δ ∧ (∑ l, ‖c.inverse 0 l‖ * δ) / R ≤ 1 ∧
      ∀ i : Fin k, (∑ l, ‖c.inverse i.succ l‖ * δ) / ρ ≤ r' := by
  dsimp only
  have hd : 0 < min R (ρ*r')/2 := by positivity
  have hrow (i) : (∑ l, ‖c.inverse i l‖ * (min R (ρ*r')/2)) ≤ min R (ρ*r') := by
    rw [← Finset.sum_mul]
    nlinarith [mul_le_mul_of_nonneg_right (c.inverse_row i) hd.le]
  refine ⟨hd,(div_le_iff₀ hR).mpr (by simpa using (hrow 0).trans (min_le_left _ _)),?_⟩
  intro i
  exact (div_le_iff₀ hρ).mpr (by simpa [mul_comm] using (hrow i.succ).trans (min_le_right _ _))

#print axioms chooseChart
#print axioms Chart.scaled_forward
#print axioms Chart.inverse_radius
#print axioms simplex_axis_bound
#print axioms simplex_axis_real

end AD470.NodeChart
