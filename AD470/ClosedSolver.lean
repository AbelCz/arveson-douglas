import AD470.CompactHomotopy
import AD470.CorrectionLimit
import AD470.GraphApprox

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace AD470.MovingSolver
open WeakDolbeault FormRows SolverEnergy ExteriorHomotopy

private theorem on_smooth {d s : ℕ} (f g : FormClosure.Fields d s)
    (hf : ∀ t, ContDiff ℝ ∞ (f t) ∧ HasCompactSupport (f t))
    (hz : f (fun _ => false) = 0)
    (hd : ∀ t i x, (∑ j, dbarCoord j (fun y => row d t f j y i) x) = g t x i) :
    WeakD (productHomotopy f) (f - productHomotopy g) := by
  apply CompactHomotopy.compact_identity f g _ _ hz hd
  · intro t a
    exact (contDiff_apply ℝ ℂ a).comp (hf t).1
  · intro t a
    exact (hf t).2.comp_left (g := fun v : Fin s → ℂ => v a) rfl

private theorem two_limits {d : ℕ} (I : Ideal (Poly d)) (L r : ℕ) (b : Fields I L r)
    (hf : Finite I L r b) (h : GraphApprox.Data I L r b) : WeakD (productHomotopy b) b := by
  have hc (m) : Finite I L r (GraphApprox.cut m b) := (finite_iff ..).2
    ⟨fun t => (h.cut_finite m t).1, fun t => (h.cut_finite m t).2⟩
  have he (m) : Finite I L r (GraphApprox.comm m b) := (finite_iff ..).2
    ⟨fun t => (h.comm_finite m t).1, fun t => (h.comm_finite m t).2⟩
  have hmoll (m) : WeakD (productHomotopy (GraphApprox.cut m b))
      (GraphApprox.cut m b - productHomotopy (GraphApprox.comm m b)) := by
    have hu (l) : Finite I L r (GraphApprox.approx m l b) :=
      SolverPassage.compact_finite I L r _ (fun t => (h.regular m l t).1.continuous)
        (fun t => (h.regular m l t).2)
    have hv (l) : Finite I L r (GraphApprox.derivApprox m l b) :=
      SolverPassage.compact_finite I L r _ (fun t => (h.regular_deriv m l t).1.continuous)
        (fun t => (h.regular_deriv m l t).2)
    exact CorrectionLimit.pass I L r hu hv (hc m) (he m) (h.smooth_limit m) (h.smooth_deriv_limit m)
      (fun l => on_smooth _ _ (h.regular m l) (h.vacuum m l) (h.classical_row m l))
  have hlim := CorrectionLimit.pass I L r hc he hf (finite_zero I L r)
    h.cutoff_limit h.cutoff_deriv_limit hmoll
  simpa only [SolverPassage.homotopy_zero,sub_zero] using hlim

/-- The distributional primitive for every positive-degree finite-energy form
in the fixed physical coefficient spaces, together with its moving norm bound. -/
theorem productHomotopy_on_closed {d L r q : ℕ} (I : Ideal (Poly d)) (_hq : q + 1 ≤ d)
    (b : Fields I L r) (hm : ∀ t, Measurable (b t)) (hf : total I L r b < ⊤)
    (hp : Pure b (q+1)) (hb : WeakD b 0) :
    Pure (productHomotopy b) q ∧ WeakD (productHomotopy b) b ∧
      norm I L r (productHomotopy b) ≤ (MovingHomotopyBound.bound I L r d).toReal * norm I L r b := by
  have hfin : Finite I L r b := ⟨hm,hf⟩
  have hz := hp (fun _ => false) (by simp [ExteriorHomotopy.weight])
  have ha := GraphApprox.graph I L r b hm (((finite_iff ..).1 hfin).2) hb hz
  exact ⟨productHomotopy_lowers b q hp, two_limits I L r b hfin ha,
    productHomotopy_norm_le I L r b hm hf⟩

end AD470.MovingSolver
