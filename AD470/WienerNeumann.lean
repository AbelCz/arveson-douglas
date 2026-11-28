import AD470.WienerConvolution
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.MetricSpace.Contracting

/-! Neumann correction on the complete space of actual absolutely summable
complex coefficient arrays, with multiplication equal to addition-fiber convolution. -/

noncomputable section
open scoped BigOperators ENNReal NNReal Topology
open Filter
open AD470.WienerConvolution
namespace AD470.WienerNeumann

variable {S : Type*}

abbrev L1 (S : Type*) := lp (fun _ : S => ℂ) 1

theorem memL1_iff (f : S → ℂ) : Memℓp f 1 ↔ AbsolutelySummable f := by
  simpa [AbsolutelySummable] using
    (memℓp_gen_iff (p := (1 : ℝ≥0∞)) (f := f) (by simp))

def pack (f : S → ℂ) (hf : AbsolutelySummable f) : L1 S :=
  ⟨f, (memL1_iff f).mpr hf⟩

theorem absSummable (f : L1 S) : AbsolutelySummable (fun x => f x) :=
  (memL1_iff _).mp (lp.memℓp f)

theorem norm_eq_normOne (f : L1 S) : ‖f‖ = normOne (fun x => f x) := by
  simpa [normOne] using lp.norm_eq_tsum_rpow (p := (1 : ℝ≥0∞)) (by simp) f

def leftMultiply [Add S] (k f : L1 S) : L1 S :=
  pack (convolution k f) (convolution_summable_and_bound (absSummable k) (absSummable f)).1

theorem leftMultiply_norm [Add S] (k f : L1 S) :
    ‖leftMultiply k f‖ ≤ ‖k‖ * ‖f‖ := by
  simpa only [norm_eq_normOne] using
    (convolution_summable_and_bound (absSummable k) (absSummable f)).2

private theorem fiber_summable [Add S] (k f : L1 S) (c : S) :
    Summable (fun p : Fiber c => k p.val.1 * f p.val.2) :=
  (summable_mul_of_summable_norm (absSummable k) (absSummable f)).subtype _

theorem leftMultiply_sub [Add S] (k f g : L1 S) :
    leftMultiply k (f-g) = leftMultiply k f - leftMultiply k g := by
  apply lp.ext
  funext c
  change (∑' p : Fiber c, k p.val.1 * (f p.val.2 - g p.val.2)) = _
  simpa only [mul_sub] using (fiber_summable k f c).tsum_sub (fiber_summable k g c)

@[simp] theorem leftMultiply_zero [Add S] (k : L1 S) :
    leftMultiply k 0 = 0 := by
  apply lp.ext
  funext c
  change (∑' p : Fiber c, k p.val.1 * 0) = 0
  simp

theorem leftMultiply_dist [Add S] (k f g : L1 S) :
    dist (leftMultiply k f) (leftMultiply k g) ≤ ‖k‖ * dist f g := by
  simp only [dist_eq_norm, ← leftMultiply_sub]
  exact leftMultiply_norm k (f-g)

/-- Fixed point, uniqueness, convergence in the actual coefficient norm, and the
    geometric bound for an affine contraction on the actual coefficient arrays. -/
theorem solve_contraction (a : L1 S) (T : L1 S → L1 S) (q : ℝ≥0) (hq : q < 1)
    (hzero : T 0 = 0) (hT : ∀ f g, dist (T f) (T g) ≤ (q : ℝ) * dist f g) :
    ∃ v : L1 S, v = a + T v ∧ ‖v‖ ≤ ‖a‖ / (1-(q : ℝ)) ∧
      Tendsto (fun n : ℕ => (fun f => a + T f)^[n] 0) atTop (𝓝 v) ∧
      ∀ w : L1 S, w = a + T w → w = v := by
  let F (f : L1 S) := a + T f
  have hc : ContractingWith q F := ⟨hq, LipschitzWith.of_dist_le_mul (fun f g => by
    change dist (a + T f) (a + T g) ≤ _
    rw [dist_add_left]
    exact hT f g)⟩
  refine ⟨hc.fixedPoint F, hc.fixedPoint_isFixedPt.eq.symm, ?_,
    hc.tendsto_iterate_fixedPoint 0, ?_⟩
  · simpa only [F, hzero, add_zero, dist_zero_left] using hc.dist_fixedPoint_le 0
  · intro w hw
    exact hc.fixedPoint_unique hw.symm

/-- A small convolution kernel yields a unique bounded coefficient solution.
    The norm bound is independent of the number of longitudinal or transverse variables. -/
theorem solve_convolution [Add S] (a k : L1 S) (hk : ‖k‖ < 1) :
    ∃ v : L1 S, v = a + leftMultiply k v ∧ ‖v‖ ≤ ‖a‖ / (1-‖k‖) ∧
      Tendsto (fun n : ℕ => (fun f => a + leftMultiply k f)^[n] 0) atTop (𝓝 v) ∧
      ∀ w : L1 S, w = a + leftMultiply k w → w = v :=
  solve_contraction a (leftMultiply k) ‖k‖₊ hk (leftMultiply_zero k) (leftMultiply_dist k)

/-- Same exact bound and solution written entirely in terms of raw coefficient
    arrays, their unconditional sums, and their absolute coefficient norm. -/
theorem coefficient_solution [Add S] {a k : S → ℂ} (ha : AbsolutelySummable a)
    (hk : AbsolutelySummable k) (hsmall : normOne k < 1) :
    ∃ v : S → ℂ, AbsolutelySummable v ∧ (∀ c, v c = a c + convolution k v c) ∧
      normOne v ≤ normOne a / (1-normOne k) := by
  let aa := pack a ha
  let kk := pack k hk
  have h : ‖kk‖ < 1 := by simpa only [norm_eq_normOne] using hsmall
  obtain ⟨v, hv, hnorm, _, _⟩ := solve_convolution aa kk h
  refine ⟨v, absSummable v, ?_, ?_⟩
  · intro c
    exact congrArg (fun x : L1 S => x c) hv
  · simpa only [norm_eq_normOne] using hnorm

/-- Perturbation of a provisional inverse a by a small transverse correction e.
    The solution satisfies v + (a*e)*v = a. The contraction bound is derived
    from the measured norms of a and e. -/
theorem corrected_coefficients [Add S] {a e : S → ℂ} (ha : AbsolutelySummable a)
    (he : AbsolutelySummable e) (hsmall : normOne a * normOne e ≤ 1/2) :
    ∃ v : S → ℂ, AbsolutelySummable v ∧
      (∀ c, v c + convolution (convolution a e) v c = a c) ∧
      normOne v ≤ 2 * normOne a := by
  let aa := pack a ha
  let ee := pack e he
  let k := leftMultiply aa ee
  have hk : ‖k‖ ≤ 1/2 := (leftMultiply_norm aa ee).trans (by
    simpa only [norm_eq_normOne] using hsmall)
  have contract (f g : L1 S) :
      dist (-leftMultiply k f) (-leftMultiply k g) ≤ ((1/2 : ℝ≥0) : ℝ) * dist f g := by
    rw [dist_neg_neg]
    exact (leftMultiply_dist k f g).trans (mul_le_mul_of_nonneg_right hk dist_nonneg)
  obtain ⟨v, hv, hnorm, _, _⟩ := solve_contraction aa (fun f => -leftMultiply k f) (1/2)
    (by apply NNReal.coe_lt_coe.mp; norm_num) (by simp) contract
  refine ⟨v, absSummable v, ?_, ?_⟩
  · intro c
    have step := congrArg (fun x : L1 S => x c) hv
    change v c = a c + -(convolution (convolution a e) v c) at step
    exact (eq_sub_iff_add_eq).mp (by simpa only [sub_eq_add_neg] using step)
  · have simple : ‖v‖ ≤ 2 * ‖aa‖ := by
      norm_num at hnorm
      linarith
    simpa only [norm_eq_normOne] using simple

/-- Substitution of ρ times each transverse coordinate, with the longitudinal
    scale already incorporated into the coefficient array. -/
def scaleTransverse {d : ℕ} (B : MixedIndex d → ℂ) (ρ : ℝ) (p : MixedIndex d) : ℂ :=
  (ρ : ℂ) ^ (∑ i, p.2 i) * B p

/-- Coefficients of B(Ru,ρv) - B(Ru,0), after absorbing R into B. -/
def transverseDifference {d : ℕ} (B : MixedIndex d → ℂ) (ρ : ℝ) : MixedIndex d → ℂ :=
  fun p => scaleTransverse B ρ p - scaleTransverse B 0 p

theorem transverse_difference_bound {d : ℕ} {B : MixedIndex d → ℂ}
    (hB : AbsolutelySummable B) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    AbsolutelySummable (transverseDifference B ρ) ∧
      normOne (transverseDifference B ρ) ≤ ρ * normOne B := by
  have point (p : MixedIndex d) : ‖transverseDifference B ρ p‖ ≤ ρ * ‖B p‖ := by
    let total := ∑ i, p.2 i
    change ‖(ρ : ℂ) ^ total * B p - ((0 : ℝ) : ℂ) ^ total * B p‖ ≤ _
    by_cases hz : total = 0
    · simpa [hz] using mul_nonneg hρ (norm_nonneg (B p))
    · have hpow : ρ ^ total ≤ ρ := by
        simpa using (pow_le_pow_of_le_one hρ hρ₁ (show 1 ≤ total by omega))
      simpa only [Complex.ofReal_zero, zero_pow hz, zero_mul, sub_zero, norm_mul,
        norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ] using
        (mul_le_mul_of_nonneg_right hpow (norm_nonneg (B p)))
  have hscaled : Summable (fun p => ρ * ‖B p‖) := hB.mul_left ρ
  have habs : AbsolutelySummable (transverseDifference B ρ) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) point hscaled
  exact ⟨habs, (habs.tsum_le_tsum point hscaled).trans_eq (hB.tsum_mul_left ρ)⟩

/-- An explicit common bound on ρ guarantees the manuscript's factor-two
    correction estimate for the actual scaled mixed coefficients. -/
theorem corrected_transverse_solution {d : ℕ} {a B : MixedIndex d → ℂ}
    (ha : AbsolutelySummable a) (hB : AbsolutelySummable B) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hradius : ρ ≤ 1/(2*(1+normOne a*normOne B))) :
    ∃ v : MixedIndex d → ℂ, AbsolutelySummable v ∧
      (∀ c, v c + convolution (convolution a (transverseDifference B ρ)) v c = a c) ∧
      normOne v ≤ 2 * normOne a := by
  have he := transverse_difference_bound hB hρ hρ₁
  have ha0 : 0 ≤ normOne a := tsum_nonneg fun _ => norm_nonneg _
  have hB0 : 0 ≤ normOne B := tsum_nonneg fun _ => norm_nonneg _
  have hpositive : 0 < 2 * (1 + normOne a * normOne B) := by positivity
  have hsize := (le_div_iff₀ hpositive).mp hradius
  apply corrected_coefficients ha he.1
  calc
    normOne a * normOne (transverseDifference B ρ) ≤ normOne a * (ρ * normOne B) :=
      mul_le_mul_of_nonneg_left he.2 ha0
    _ ≤ 1/2 := by linarith

end AD470.WienerNeumann
