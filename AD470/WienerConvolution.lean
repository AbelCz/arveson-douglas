import AD470.LaurentSplit
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
Discrete convolution for the coefficient spaces in the Laurent split. A coefficient
at c is the unconditional sum over all ordered pairs with sum c. This treats the
integer longitudinal exponent and the nonnegative transverse multi-index uniformly.
-/

noncomputable section
open scoped BigOperators
namespace AD470.WienerConvolution

variable {S : Type*}

/-- Unweighted absolute coefficient sum. Its use as a norm is restricted to
    absolutely summable families. -/
def normOne (f : S → ℂ) : ℝ := ∑' x, ‖f x‖

def AbsolutelySummable (f : S → ℂ) : Prop := Summable fun x => ‖f x‖

structure Coefficients (S : Type*) where
  coeff : S → ℂ
  summable_norm : AbsolutelySummable coeff

def addPair [Add S] (p : S × S) : S := p.1 + p.2

abbrev Fiber [Add S] (c : S) := (addPair : S × S → S) ⁻¹' {c}

def convolution [Add S] (f g : S → ℂ) (c : S) : ℂ :=
  ∑' p : Fiber c, f p.val.1 * g p.val.2

private def mass [Add S] (f g : S → ℂ) (c : S) : ℝ :=
  ∑' p : Fiber c, ‖f p.val.1‖ * ‖g p.val.2‖

private theorem mass_hasSum [Add S] {f g : S → ℂ}
    (hf : AbsolutelySummable f) (hg : AbsolutelySummable g) :
    HasSum (mass f g) (normOne f * normOne g) := by
  have hs := hf.mul_of_nonneg hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have total : HasSum (fun p : S × S => ‖f p.1‖ * ‖g p.2‖) (normOne f * normOne g) :=
    hs.hasSum_iff.mpr (hf.tsum_mul_tsum hg hs).symm
  exact total.tsum_fiberwise addPair

private theorem coeff_le_mass [Add S] {f g : S → ℂ}
    (hf : AbsolutelySummable f) (hg : AbsolutelySummable g) (c : S) :
    ‖convolution f g c‖ ≤ mass f g c := by
  have hs : Summable (fun p : Fiber c => ‖f p.val.1 * g p.val.2‖) :=
    (hf.mul_norm hg).subtype _
  simpa only [convolution, mass, norm_mul] using norm_tsum_le_tsum_norm hs

/-- Absolute summability of Cauchy convolution, with its sharp coefficient norm bound. -/
theorem convolution_summable_and_bound [Add S] {f g : S → ℂ}
    (hf : AbsolutelySummable f) (hg : AbsolutelySummable g) :
    AbsolutelySummable (convolution f g) ∧
    normOne (convolution f g) ≤ normOne f * normOne g := by
  have hm := mass_hasSum hf hg
  have hc : AbsolutelySummable (convolution f g) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (coeff_le_mass hf hg) hm.summable
  exact ⟨hc, (hc.tsum_le_tsum (coeff_le_mass hf hg) hm.summable).trans_eq hm.tsum_eq⟩

def multiply [Add S] (f g : Coefficients S) : Coefficients S :=
  ⟨convolution f.coeff g.coeff, (convolution_summable_and_bound f.summable_norm g.summable_norm).1⟩

theorem multiply_norm_le [Add S] (f g : Coefficients S) :
    normOne (multiply f g).coeff ≤ normOne f.coeff * normOne g.coeff :=
  (convolution_summable_and_bound f.summable_norm g.summable_norm).2

/-- This is the coefficient index for one Laurent variable and k transverse variables. -/
abbrev MixedIndex (k : ℕ) := ℤ × (Fin k → ℕ)

private def splitFiber [Add S] (n : ℤ) (d : S) :
    ℤ × Fiber d ≃ Fiber (n,d) where
  toFun p := ⟨((p.1,p.2.val.1), (n-p.1,p.2.val.2)), by
    change (p.1 + (n-p.1), p.2.val.1 + p.2.val.2) = (n,d)
    exact Prod.ext (by omega) p.2.property⟩
  invFun p := (p.val.1.1, ⟨(p.val.1.2,p.val.2.2), congrArg Prod.snd p.property⟩)
  left_inv p := by rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · have h := congrArg Prod.fst p.property
        change p.val.1.1 + p.val.2.1 = n at h
        change n - p.val.1.1 = p.val.2.1
        omega
      · rfl

/-- On the mixed coefficient space multiplication in the transverse variables
    occurs inside ordinary bilateral convolution in the longitudinal variable. -/
theorem mixed_convolution [Add S] {f g : ℤ × S → ℂ}
    (hf : AbsolutelySummable f) (hg : AbsolutelySummable g) (n : ℤ) (d : S) :
    convolution f g (n,d) = ∑' l : ℤ,
      convolution (fun a => f (l,a)) (fun b => g (n-l,b)) d := by
  let term (p : Fiber (n,d)) := f p.val.1 * g p.val.2
  have hs : Summable term := (summable_mul_of_summable_norm hf hg).subtype _
  have he := ((splitFiber n d).summable_iff).mpr hs
  change (∑' p, term p) = _
  rw [← (splitFiber n d).tsum_eq term]
  exact he.tsum_prod

private def intFiber (n : ℤ) : ℤ ≃ Fiber n where
  toFun x := ⟨(x,n-x), by change x + (n-x) = n; omega⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have h := p.property
      change p.val.1 + p.val.2 = n at h
      change n-p.val.1 = p.val.2
      omega

/-- Extend a polynomial coefficient list by zero to the bilateral integer axis. -/
def polynomial {m : ℕ} (a : Fin (m+1) → ℂ) (x : ℤ) : ℂ :=
  if hx : 0 ≤ x ∧ x < ((m+1 : ℕ) : ℤ) then a ⟨x.toNat, by omega⟩ else 0

private theorem polynomial_at {m : ℕ} (a : Fin (m+1) → ℂ) (l : Fin (m+1)) :
    polynomial a (l.val : ℤ) = a l := by
  have hl := l.isLt
  have hw : 0 ≤ (l.val : ℤ) ∧ (l.val : ℤ) < ((m+1 : ℕ) : ℤ) := by omega
  simp only [polynomial, dif_pos hw, Int.toNat_natCast]

private theorem finite_axis_sum {V : Type*} [NormedAddCommGroup V] {m : ℕ} (f : ℤ → V)
    (hf : ∀ x, x < 0 ∨ ((m+1 : ℕ) : ℤ) ≤ x → f x = 0) :
    (∑' x, f x) = ∑ l : Fin (m+1), f (l.val : ℤ) := by
  let e (l : Fin (m+1)) : ℤ := l.val
  have hi : Function.Injective e := by
    intro a b h
    apply Fin.ext
    exact Int.natCast_inj.mp h
  have hsupport : Function.support f ⊆ Set.range e := by
    intro x hx
    have hw : 0 ≤ x ∧ x < ((m+1 : ℕ) : ℤ) := by
      by_contra h
      exact hx (hf x (by omega))
    refine ⟨⟨x.toNat, by omega⟩, ?_⟩
    change ((x.toNat : ℕ) : ℤ) = x
    omega
  rw [← hi.tsum_eq hsupport, tsum_fintype]

/-- The actual complex Wiener convolution with a polynomial in the integer
    variable equals the finite formula even for an arbitrary right factor. -/
theorem polynomial_convolution {m : ℕ} (a : Fin (m+1) → ℂ) (g : ℤ → ℂ) (n : ℤ) :
    convolution (polynomial a) g n = ∑ l : Fin (m+1), a l * g (n - (l.val : ℤ)) := by
  unfold convolution
  rw [← (intFiber n).tsum_eq]
  change (∑' x : ℤ, polynomial a x * g (n-x)) = _
  rw [finite_axis_sum (m := m) (fun x => polynomial a x * g (n-x)) (by
    intro x hx
    have hw : ¬ (0 ≤ x ∧ x < ((m+1 : ℕ) : ℤ)) := by omega
    simp only [polynomial, dif_neg hw, zero_mul])]
  simp only [polynomial_at]

/-- Exact agreement with the polynomial-matrix action in LaurentSplit. -/
theorem polynomial_matrix_convolution {m b s : ℕ} (A : LaurentSplit.MatrixCoeffs ℂ m b s)
    (v : LaurentSplit.Bilateral ℂ s) (n : ℤ) (r : Fin b) :
    (∑ c : Fin s, convolution (polynomial (fun l => A l r c)) (fun z => v z c) n) =
      LaurentSplit.convolve A v n r := by
  simp only [polynomial_convolution, LaurentSplit.convolve]
  exact Finset.sum_comm

/-- Polynomial coefficients define an actual Wiener element on the bilateral axis. -/
theorem polynomial_summable {m : ℕ} (a : Fin (m+1) → ℂ) :
    AbsolutelySummable (polynomial a) := by
  apply summable_of_finite_support
  apply (Set.finite_range (fun l : Fin (m+1) => (l.val : ℤ))).subset
  intro x hx
  by_cases hw : 0 ≤ x ∧ x < ((m+1 : ℕ) : ℤ)
  · refine ⟨⟨x.toNat, by omega⟩, ?_⟩
    change ((x.toNat : ℕ) : ℤ) = x
    omega
  · exact False.elim (hx (by simp only [polynomial, dif_neg hw, norm_zero]))

theorem normOne_polynomial {m : ℕ} (a : Fin (m+1) → ℂ) :
    normOne (polynomial a) = ∑ l, ‖a l‖ := by
  unfold normOne
  rw [finite_axis_sum (m := m) (fun x => ‖polynomial a x‖) (by
    intro x hx
    have hw : ¬ (0 ≤ x ∧ x < ((m+1 : ℕ) : ℤ)) := by omega
    simp only [polynomial, dif_neg hw, norm_zero])]
  simp only [polynomial_at]

/-- Restricting the coefficient support to any subset is contractive in the
    actual absolute coefficient norm. -/
theorem restrict_summable_and_bound (D : Set S) {f : S → ℂ} (hf : AbsolutelySummable f) :
    AbsolutelySummable (D.indicator f) ∧ normOne (D.indicator f) ≤ normOne f := by
  classical
  have bound (x : S) : ‖D.indicator f x‖ ≤ ‖f x‖ := by
    by_cases hx : x ∈ D <;> simp [hx]
  have hres : AbsolutelySummable (D.indicator f) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) bound hf
  exact ⟨hres, hres.tsum_le_tsum bound hf⟩

/-- Applied to Q = P v₋, the mixed residual has absolute coefficient norm
    at most the product of the absolute coefficient norms of P and v. -/
theorem negative_product_bound [Add S] {f v : ℤ × S → ℂ}
    (hf : AbsolutelySummable f) (hv : AbsolutelySummable v) :
    let neg := {p : ℤ × S | p.1 < 0}.indicator v
    AbsolutelySummable (convolution f neg) ∧
      normOne (convolution f neg) ≤ normOne f * normOne v := by
  have hn := restrict_summable_and_bound {p : ℤ × S | p.1 < 0} hv
  have hp := convolution_summable_and_bound hf hn.1
  exact ⟨hp.1, hp.2.trans (mul_le_mul_of_nonneg_left hn.2 (tsum_nonneg fun _ => norm_nonneg _))⟩

/-- A polynomially supported mixed left factor gives a finite sum of transverse
    Wiener convolutions, with the same longitudinal shifts as LaurentSplit. -/
theorem mixed_polynomial_convolution [Add S] {m : ℕ} {f g : ℤ × S → ℂ}
    (hf : AbsolutelySummable f) (hg : AbsolutelySummable g)
    (hdegree : ∀ x, x < 0 ∨ ((m+1 : ℕ) : ℤ) ≤ x → ∀ a, f (x,a) = 0)
    (n : ℤ) (d : S) :
    convolution f g (n,d) = ∑ l : Fin (m+1),
      convolution (fun a => f (l.val,a)) (fun b => g (n-(l.val : ℤ),b)) d := by
  rw [mixed_convolution hf hg n d]
  apply finite_axis_sum
  intro x hx
  simp [convolution, hdegree x hx]

end AD470.WienerConvolution
