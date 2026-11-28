import AD470.WienerNeumann
import AD470.WienerLaws

/-! Isometric inclusion of the integer axis and perturbation of an actual inverse in
the mixed coefficient space. All products are the concrete addition-fiber sums. -/

noncomputable section
open scoped BigOperators
open AD470.WienerConvolution AD470.WienerNeumann
namespace AD470.WienerPerturbation

variable {S : Type*}

private def swapFiber [AddCommMonoid S] (c : S) : Fiber c ≃ Fiber c where
  toFun p := ⟨(p.val.2,p.val.1), by
    change p.val.2+p.val.1=c
    rw [add_comm]
    exact p.property⟩
  invFun p := ⟨(p.val.2,p.val.1), by
    change p.val.2+p.val.1=c
    rw [add_comm]
    exact p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem convolution_comm [AddCommMonoid S] (f g : S → ℂ) :
    convolution f g = convolution g f := by
  funext c
  unfold convolution
  rw [← (swapFiber c).tsum_eq (fun p : Fiber c => f p.val.1 * g p.val.2)]
  apply tsum_congr
  intro p
  exact mul_comm _ _

theorem convolution_add_right [Add S] {a f g : S → ℂ} (ha : AbsolutelySummable a)
    (hf : AbsolutelySummable f) (hg : AbsolutelySummable g) :
    convolution a (f+g) = convolution a f + convolution a g := by
  funext c
  have hs : Summable (fun p : Fiber c => a p.val.1 * f p.val.2) :=
    (summable_mul_of_summable_norm ha hf).subtype _
  have ht : Summable (fun p : Fiber c => a p.val.1 * g p.val.2) :=
    (summable_mul_of_summable_norm ha hg).subtype _
  simpa only [convolution, Pi.add_apply, mul_add] using hs.tsum_add ht

theorem convolution_add_left [AddCommMonoid S] {f g a : S → ℂ} (hf : AbsolutelySummable f)
    (hg : AbsolutelySummable g) (ha : AbsolutelySummable a) :
    convolution (f+g) a = convolution f a + convolution g a := by
  rw [convolution_comm (f+g) a, convolution_add_right ha hf hg,
    convolution_comm a f, convolution_comm a g]

def axisExtend (d : ℕ) (f : ℤ → ℂ) (p : MixedIndex d) : ℂ :=
  if p.2 = 0 then f p.1 else 0

private def axisIn (d : ℕ) (n : ℤ) : MixedIndex d := (n,0)

private theorem axisIn_injective (d : ℕ) : Function.Injective (axisIn d) :=
  fun _ _ he => congrArg Prod.fst he

private theorem axis_outside (d : ℕ) (f : ℤ → ℂ) :
    ∀ x ∉ Set.range (axisIn d), ‖axisExtend d f x‖ = 0 := by
  rintro ⟨n,t⟩ hx
  have ht : t ≠ 0 := fun h => hx ⟨n,Prod.ext rfl h.symm⟩
  simp [axisExtend, ht]

theorem axis_summable_iff (d : ℕ) (f : ℤ → ℂ) :
    AbsolutelySummable (axisExtend d f) ↔ AbsolutelySummable f := by
  simpa [AbsolutelySummable, Function.comp_def, axisIn, axisExtend] using
    ((axisIn_injective d).summable_iff (axis_outside d f)).symm

theorem axis_norm (d : ℕ) (f : ℤ → ℂ) : normOne (axisExtend d f) = normOne f := by
  have hs : Function.support (fun x => ‖axisExtend d f x‖) ⊆ Set.range (axisIn d) := by
    intro x hx
    by_contra h
    exact hx (axis_outside d f x h)
  simpa [normOne,axisExtend,axisIn] using ((axisIn_injective d).tsum_eq hs).symm

private def axisFiber (d : ℕ) (n : ℤ) (p : Fiber n) : Fiber (axisIn d n) :=
  ⟨((p.val.1,0),(p.val.2,0)), Prod.ext p.property (zero_add _)⟩

private theorem axisFiber_injective (d : ℕ) (n : ℤ) : Function.Injective (axisFiber d n) := by
  intro a b h
  apply Subtype.ext
  exact congrArg (fun q : Fiber (axisIn d n) => (q.val.1.1,q.val.2.1)) h

/-- The axis inclusion preserves convolution, coefficient by coefficient. -/
theorem axis_convolution (d : ℕ) (f g : ℤ → ℂ) :
    convolution (axisExtend d f) (axisExtend d g) = axisExtend d (convolution f g) := by
  funext x
  rcases x with ⟨n,t⟩
  by_cases ht : t = 0
  · subst t
    let term (p : Fiber (axisIn d n)) := axisExtend d f p.val.1 * axisExtend d g p.val.2
    have hs : Function.support term ⊆ Set.range (axisFiber d n) := by
      intro p hp
      have h₁ : p.val.1.2 = 0 := by
        by_contra hn
        exact hp (by simp [term, axisExtend, hn])
      have h₂ : p.val.2.2 = 0 := by
        by_contra hn
        exact hp (by simp [term, axisExtend, hn])
      let q : Fiber n := ⟨(p.val.1.1,p.val.2.1), congrArg Prod.fst p.property⟩
      exact ⟨q, Subtype.ext (Prod.ext (Prod.ext rfl h₁.symm) (Prod.ext rfl h₂.symm))⟩
    calc
      convolution (axisExtend d f) (axisExtend d g) (n,0) = ∑' p, term p := rfl
      _ = ∑' q : Fiber n, term (axisFiber d n q) := ((axisFiber_injective d n).tsum_eq hs).symm
      _ = axisExtend d (convolution f g) (n,0) := by simp [term, axisFiber, axisExtend, convolution]
  · have hz (p : Fiber (n,t)) : axisExtend d f p.val.1 * axisExtend d g p.val.2 = 0 := by
      by_cases h₁ : p.val.1.2 = 0
      · have h₂ : p.val.2.2 ≠ 0 := by
          intro h₂
          have he := congrArg Prod.snd p.property
          change p.val.1.2 + p.val.2.2 = t at he
          exact ht (by simpa [h₁,h₂] using he.symm)
        simp [axisExtend, h₂]
      · simp [axisExtend, h₁]
    calc
      convolution (axisExtend d f) (axisExtend d g) (n,t) = ∑' _p : Fiber (n,t), (0 : ℂ) :=
        tsum_congr hz
      _ = axisExtend d (convolution f g) (n,t) := by simp [axisExtend, ht]

theorem axis_delta (d : ℕ) : axisExtend d delta = delta := by
  funext p
  rcases p with ⟨n,t⟩
  by_cases ht : t = 0 <;> simp [axisExtend, delta, Prod.ext_iff, ht]

theorem scale_zero_axis {d : ℕ} (B : MixedIndex d → ℂ) :
    scaleTransverse B 0 = axisExtend d (fun n => B (n,0)) := by
  funext p
  rcases p with ⟨n,t⟩
  by_cases ht : t = 0
  · subst t
    simp [scaleTransverse, axisExtend]
  · have hdegree : (∑ i, t i) ≠ 0 := by
      intro hz
      apply ht
      funext i
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (t i))).mp hz i
        (Finset.mem_univ _)
    simp [scaleTransverse, axisExtend, ht, hdegree]

/-- Multiplying the already established correction equation by the base symbol
    upgrades it to an exact inverse identity. -/
theorem inverse_of_correction [AddCommMonoid S] {a b e v : S → ℂ}
    (ha : AbsolutelySummable a) (hb : AbsolutelySummable b)
    (he : AbsolutelySummable e) (hv : AbsolutelySummable v) (hba : convolution b a = delta)
    (hcorrect : ∀ c, v c + convolution (convolution a e) v c = a c) :
    convolution (b+e) v = delta ∧ convolution v (b+e) = delta := by
  have hae := (convolution_summable_and_bound ha he).1
  have hev := (convolution_summable_and_bound he hv).1
  have haev := (convolution_summable_and_bound hae hv).1
  have correction : v + convolution (convolution a e) v = a := funext hcorrect
  have collapse : convolution b (convolution (convolution a e) v) = convolution e v := by
    rw [convolution_assoc ha he hv, ← convolution_assoc hb ha hev, hba, convolution_delta_left]
  have inverse : convolution (b+e) v = delta := by
    calc
      convolution (b+e) v = convolution b v + convolution e v := convolution_add_left hb he hv
      _ = convolution b v + convolution b (convolution (convolution a e) v) := by rw [collapse]
      _ = convolution b (v + convolution (convolution a e) v) :=
        (convolution_add_right hb hv haev).symm
      _ = delta := by rw [correction, hba]
  exact ⟨inverse, (convolution_comm v (b+e)).trans inverse⟩

/-- An actual inverse on the integer axis extends to a two-sided inverse on the
    full mixed coefficient algebra at the explicit transverse radius. -/
theorem inverse_from_axis {d : ℕ} {B : MixedIndex d → ℂ} {a : ℤ → ℂ}
    (hB : AbsolutelySummable B) (ha : AbsolutelySummable a)
    (hinv : convolution (fun n => B (n,0)) a = delta) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hradius : ρ ≤ 1/(2*(1+normOne a*normOne B))) :
    AbsolutelySummable (scaleTransverse B ρ) ∧ ∃ v : MixedIndex d → ℂ,
      AbsolutelySummable v ∧ convolution (scaleTransverse B ρ) v = delta ∧
      convolution v (scaleTransverse B ρ) = delta ∧ normOne v ≤ 2 * normOne a := by
  let b := axisExtend d (fun n => B (n,0))
  let u := axisExtend d a
  let e := transverseDifference B ρ
  have hslice : AbsolutelySummable (fun n => B (n,0)) := hB.comp_injective (axisIn_injective d)
  have hb : AbsolutelySummable b := (axis_summable_iff _ _).mpr hslice
  have hu : AbsolutelySummable u := (axis_summable_iff _ _).mpr ha
  have he : AbsolutelySummable e := (transverse_difference_bound hB hρ hρ₁).1
  have hbu : convolution b u = delta := by
    rw [show convolution b u = axisExtend d (convolution (fun n => B (n,0)) a) from
      axis_convolution d _ _, hinv, axis_delta]
  have hnorm : normOne u = normOne a := axis_norm d a
  obtain ⟨v, hv, hcorrect, hsize⟩ := corrected_transverse_solution hu hB hρ hρ₁
    (by rwa [hnorm])
  have hiden := inverse_of_correction hu hb he hv hbu hcorrect
  have hsum : b + e = scaleTransverse B ρ := by
    funext c
    change axisExtend d (fun n => B (n,0)) c + (scaleTransverse B ρ c - scaleTransverse B 0 c) = _
    rw [← scale_zero_axis]
    abel
  have hs : AbsolutelySummable (b+e) := absSummable (pack b hb + pack e he)
  rw [← hsum]
  exact ⟨hs, v, hv, hiden.1, hiden.2, hsize.trans_eq (congrArg (2 * ·) hnorm)⟩

end AD470.WienerPerturbation
