import AD470.CoordinateAE
import AD470.MovingSolver

/-! Subtraction on actual finite-energy representatives through the coordinate
integrals and through the physical Gaussian change of density. -/
noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators
namespace AD470.HomotopyAE
open ProductKernel FixedComplex MovingHomotopyBound
open ExteriorHomotopy (Form part pair)
variable {k r : ℕ} (J : Ideal (Poly (k+1))) (L n : ℕ)

private theorem component_finite (f : Form (Field J L n) r) (h : total J L n f < ⊤) (t) :
    (∫⁻ x, energy J L n (f t) x ∂flat (k+1)) < ⊤ :=
  (Finset.single_le_sum (f := fun t => ∫⁻ x, energy J L n (f t) x ∂flat (k+1))
    (fun _ _ => zero_le _) (Finset.mem_univ t)).trans_lt h

private theorem part_finite (f : Form (Field J L n) (r+1)) (h : total J L n f < ⊤) :
    total J L n (part false f) < ⊤ :=
  (norm_lt_top_iff J L n _).mp ((norm_part_le J L n f false).trans_lt ((norm_lt_top_iff J L n f).mpr h))

private theorem homotopy_finite (axes : Fin r → Fin (k+1)) (f : Form (Field J L n) r)
    (hm : ∀ t, Measurable (f t)) (h : total J L n f < ⊤) :
    total J L n (homotopy r axes f) < ⊤ :=
  (norm_lt_top_iff J L n _).mp ((homotopy_bound L n J axes f hm h).trans_lt
    (ENNReal.mul_lt_top (bound_lt_top ..) ((norm_lt_top_iff J L n f).mpr h)))

theorem homotopy_sub (axes : Fin r → Fin (k+1)) (f g : Form (Field J L n) r)
    (hf : ∀ t, Measurable (f t)) (hg : ∀ t, Measurable (g t))
    (hF : total J L n f < ⊤) (hG : total J L n g < ⊤) :
    ∀ t, homotopy r axes (f-g) t =ᵐ[flat (k+1)] homotopy r axes f t - homotopy r axes g t := by
  induction r with
  | zero => intro t; simp [homotopy]
  | succ r ih =>
    intro t
    cases hb : t 0
    · let a := Fin.tail axes
      let u := part false f
      let v := part false g
      let e := Fin.tail t
      have hu : ∀ i, Measurable (u i) := fun i => hf _
      have hv : ∀ i, Measurable (v i) := fun i => hg _
      have hU := part_finite J L n f hF
      have hV := part_finite J L n g hG
      have h₁ := CoordinateAE.operator_sub J L n (axes 0) .cauchyGreen
        (f (Fin.cons true e)) (g (Fin.cons true e)) (hf _) (hg _)
        (component_finite J L n f hF _) (component_finite J L n g hG _)
      have h₂ := CoordinateAE.operator_congr (axes 0) .bargmann
        (measurable_homotopy a (u-v) (fun i => (hu i).sub (hv i)) e)
        ((measurable_homotopy a u hu e).sub (measurable_homotopy a v hv e))
        (ih a u v hu hv hU hV e)
      have h₃ := CoordinateAE.operator_sub J L n (axes 0) .bargmann
        (homotopy r a u e) (homotopy r a v e)
        (measurable_homotopy a u hu e) (measurable_homotopy a v hv e)
        (component_finite J L n _ (homotopy_finite J L n a u hu hU) e)
        (component_finite J L n _ (homotopy_finite J L n a v hv hV) e)
      filter_upwards [h₁,h₂.trans h₃] with x hx hy
      simp only [homotopy,pair,hb,Bool.false_eq_true,if_false,Pi.add_apply,Pi.sub_apply]
      exact (congrArg₂ (· + ·) hx hy).trans (by
        simp only [Pi.sub_apply,componentOp,a,u,v,e,part]
        abel)
    · simp only [homotopy,pair,hb,if_true,Pi.zero_apply,sub_self]
      rfl

/-- Subtraction survives undoing the scalar Gaussian half-density on the
physical product solver, in every dimension. -/
theorem productHomotopy_sub {d : ℕ} (I : Ideal (Poly d)) (f g : MovingSolver.Fields I L n)
    (hf : ∀ t, Measurable (f t)) (hg : ∀ t, Measurable (g t))
    (hF : MovingSolver.total I L n f < ⊤) (hG : MovingSolver.total I L n g < ⊤) :
    ∀ t, MovingSolver.productHomotopy (f-g) t =ᵐ[flat d]
      MovingSolver.productHomotopy f t - MovingSolver.productHomotopy g t := by
  cases d with
  | zero =>
    intro t
    apply Filter.Eventually.of_forall
    intro x
    simp [MovingSolver.productHomotopy,MovingSolver.unweight,homotopy]
  | succ k =>
    have h := homotopy_sub I L n id (MovingSolver.weight f) (MovingSolver.weight g)
      (MovingSolver.measurable_weight I L n f hf) (MovingSolver.measurable_weight I L n g hg)
      ((MovingSolver.total_weight I L n f).symm ▸ hF) ((MovingSolver.total_weight I L n g).symm ▸ hG)
    have hs : MovingSolver.weight (f-g) = MovingSolver.weight f - MovingSolver.weight g := by
      funext t x
      exact smul_sub _ _ _
    intro t
    filter_upwards [h t] with x hx
    simp only [MovingSolver.productHomotopy,MovingSolver.unweight,hs,Pi.sub_apply]
    rw [hx]
    exact smul_sub _ _ _

end AD470.HomotopyAE
