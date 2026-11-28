import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Matrix.Mul

/-!
The longitudinal variable is indexed by integers. Its transverse coefficients can live
in any commutative ring, including a ring of absolutely convergent power series.
Every convolution used here has one polynomial factor and consists of finite sums.
-/

noncomputable section
open scoped BigOperators
open Polynomial
namespace AD470.LaurentSplit

variable {R : Type*} [CommRing R] {m j b s h : ℕ}

/-- Coefficients of a vector of bilateral series in the longitudinal coordinate. -/
abbrev Bilateral (R : Type*) (s : ℕ) := ℤ → Fin s → R

/-- A polynomial matrix of longitudinal degree at most m, with trailing zeros allowed. -/
abbrev MatrixCoeffs (R : Type*) (m b s : ℕ) := Fin (m + 1) → Fin b → Fin s → R

def convolve (A : MatrixCoeffs R m b s) (v : Bilateral R s) : Bilateral R b :=
  fun n r => ∑ l, ∑ c, A l r c * v (n - (l.val : ℤ)) c

def nonnegative (v : Bilateral R s) : Bilateral R s :=
  fun n c => if 0 ≤ n then v n c else 0

def negative (v : Bilateral R s) : Bilateral R s :=
  fun n c => if n < 0 then v n c else 0

def remainder (P : MatrixCoeffs R j s h) (v : Bilateral R h) : Bilateral R s :=
  convolve P (negative v)

def SupportedIn (q : Bilateral R s) (length : ℕ) : Prop :=
  ∀ n, n < 0 ∨ (length : ℤ) ≤ n → ∀ c, q n c = 0

theorem split_convolution (P : MatrixCoeffs R j s h) (v : Bilateral R h) :
    convolve P v = convolve P (nonnegative v) + remainder P v := by
  have split (k : ℤ) (c : Fin h) : v k c = nonnegative v k c + negative v k c := by
    by_cases hk : 0 ≤ k
    · simp [nonnegative, negative, hk, not_lt.mpr hk]
    · simp [nonnegative, negative, hk, lt_of_not_ge hk]
  funext n r
  change (∑ l, ∑ c, P l r c * v (n - (l.val : ℤ)) c) =
    (∑ l, ∑ c, P l r c * nonnegative v (n - (l.val : ℤ)) c) +
    (∑ l, ∑ c, P l r c * negative v (n - (l.val : ℤ)) c)
  simp only [← Finset.sum_add_distrib, ← mul_add, ← split]

/-- Q = P v₋ also equals H - P v₊ when P v = H. -/
theorem remainder_eq_sub (P : MatrixCoeffs R j s h) (v : Bilateral R h)
    (H : Bilateral R s) (hPv : convolve P v = H) :
    remainder P v = H - convolve P (nonnegative v) := by
  rw [← hPv, split_convolution P v]
  rw [add_comm (convolve P (nonnegative v)), add_sub_cancel_right]

/-- Q has no negative longitudinal powers by its analytic expression, and no powers
    at least j by its strictly negative expression. -/
theorem remainder_support (P : MatrixCoeffs R j s h) (v : Bilateral R h)
    (H : Bilateral R s) (hPv : convolve P v = H)
    (hH : ∀ n, n < 0 → ∀ c, H n c = 0) : SupportedIn (remainder P v) j := by
  intro n hn r
  rcases hn with hn | hn
  · rw [remainder_eq_sub P v H hPv]
    change H n r - (∑ l, ∑ c, P l r c * nonnegative v (n - (l.val : ℤ)) c) = 0
    rw [hH n hn r]
    have z : ∀ l : Fin (j+1), ¬ 0 ≤ n - (l.val : ℤ) := by
      intro l
      omega
    simp only [nonnegative, z, if_false, mul_zero, Finset.sum_const_zero, sub_zero]
  · change (∑ l, ∑ c, P l r c * negative v (n - (l.val : ℤ)) c) = 0
    have z : ∀ l : Fin (j+1), ¬ n - (l.val : ℤ) < 0 := by
      intro l
      have hl := l.isLt
      omega
    simp [negative, z]

def truncate (j : ℕ) (q : Bilateral R s) : Fin j → Fin s → R :=
  fun t c => q (t.val : ℤ) c

def extend (q : Fin j → Fin s → R) : Bilateral R s :=
  fun n c => if hw : 0 ≤ n ∧ n < (j : ℤ) then q ⟨n.toNat, by omega⟩ c else 0

theorem extend_truncate (q : Bilateral R s) (hq : SupportedIn q j) :
    extend (truncate j q) = q := by
  funext n c
  by_cases hw : 0 ≤ n ∧ n < (j : ℤ)
  · have hcast : ((n.toNat : ℕ) : ℤ) = n := by omega
    simp [extend, truncate, hw, hcast]
  · simp [extend, hw, hq n (by omega) c]

theorem convolve_support (A : MatrixCoeffs R m b s) (q : Bilateral R s)
    (hq : SupportedIn q j) : SupportedIn (convolve A q) (j+m) := by
  intro n hn r
  change (∑ l, ∑ c, A l r c * q (n - (l.val : ℤ)) c) = 0
  apply Finset.sum_eq_zero
  intro l _
  apply Finset.sum_eq_zero
  intro c _
  have hl := l.isLt
  rw [hq _ (by rcases hn with hn | hn <;> omega) c, mul_zero]

/-- The j+m transverse equations, with out-of-range source entries interpreted as zero. -/
def Equations (A : MatrixCoeffs R m b s) (q : Fin j → Fin s → R) : Prop :=
  ∀ n : Fin (j+m), ∀ r : Fin b,
    (∑ l, ∑ c, A l r c * extend q ((n.val : ℤ) - (l.val : ℤ)) c) = 0

/-- Testing exactly the displayed j+m coefficients is equivalent to the full kernel
    equation on the decoded finite column. This includes j=0 and m=0. -/
theorem exact_equations (A : MatrixCoeffs R m b s) (q : Fin j → Fin s → R) :
    convolve A (extend q) = 0 ↔ Equations A q := by
  constructor
  · intro he n r
    exact congrFun (congrFun he (n.val : ℤ)) r
  · intro he
    have hs : SupportedIn (extend q) j := by
      intro n hn c
      have hw : ¬ (0 ≤ n ∧ n < (j : ℤ)) := by omega
      simp [extend, hw]
    have ht := convolve_support A (extend q) hs
    funext n r
    by_cases hw : 0 ≤ n ∧ n < ((j+m : ℕ) : ℤ)
    · let k : Fin (j+m) := ⟨n.toNat, by omega⟩
      have hk : (k.val : ℤ) = n := by
        dsimp [k]
        omega
      simpa only [hk] using he k r
    · exact ht n (by omega) r

/-- Actual polynomial matrix represented by the finite coefficient array. -/
def symbol (A : MatrixCoeffs R m b s) : Matrix (Fin b) (Fin s) R[X] :=
  fun r c => ∑ l : Fin (m+1), monomial l.val (A l r c)

/-- Polynomial represented by the j retained coefficients of a source column. -/
def decode (q : Fin j → Fin s → R) : Fin s → R[X] :=
  fun c => ∑ t : Fin j, monomial t.val (q t c)

private theorem extend_entry (q : Fin j → Fin s → R) (n l : ℕ) (c : Fin s) :
    extend q ((n : ℤ) - (l : ℤ)) c =
      ∑ t : Fin j, if l + t.val = n then q t c else 0 := by
  classical
  by_cases hw : 0 ≤ (n : ℤ) - (l : ℤ) ∧ (n : ℤ) - (l : ℤ) < (j : ℤ)
  · let t₀ : Fin j := ⟨((n : ℤ) - (l : ℤ)).toNat, by omega⟩
    rw [Finset.sum_eq_single t₀]
    · have he : l + t₀.val = n := by
        dsimp [t₀]
        omega
      simp only [extend, dif_pos hw, if_pos he]
      rfl
    · intro t _ hne
      have he : l + t.val ≠ n := by
        intro he
        apply hne
        apply Fin.ext
        dsimp [t₀]
        omega
      simp [he]
    · simp
  · have he (t : Fin j) : l + t.val ≠ n := by
      have ht := t.isLt
      omega
    simp only [extend, dif_neg hw, he, if_false, Finset.sum_const_zero]

theorem decoded_product_coeff (A : MatrixCoeffs R m b s) (q : Fin j → Fin s → R)
    (n : ℕ) (r : Fin b) :
    ((symbol A).mulVec (decode q) r).coeff n = convolve A (extend q) (n : ℤ) r := by
  classical
  simp only [Matrix.mulVec, dotProduct, symbol, decode, Finset.mul_sum, Finset.sum_mul,
    monomial_mul_monomial, finset_sum_coeff, coeff_monomial, convolve, extend_entry]
  have swap (c : Fin s) :
      (∑ t : Fin j, ∑ l : Fin (m+1), if l.val + t.val = n then A l r c * q t c else 0) =
      ∑ l : Fin (m+1), ∑ t : Fin j, if l.val + t.val = n then A l r c * q t c else 0 :=
    Finset.sum_comm
  simp_rw [swap]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro t _
  by_cases he : l.val + t.val = n <;> simp [he]

/-- An ordinary polynomial vector lies in the kernel of the polynomial matrix
    precisely when its j retained coefficients solve the finite transverse system. -/
theorem polynomial_kernel_iff_equations (A : MatrixCoeffs R m b s) (q : Fin j → Fin s → R) :
    (symbol A).mulVec (decode q) = 0 ↔ Equations A q := by
  constructor
  · intro hp n r
    have hz := congrArg (fun f : Fin b → R[X] => (f r).coeff n.val) hp
    simpa only [decoded_product_coeff, Pi.zero_apply, coeff_zero] using hz
  · intro he
    have hf := (exact_equations A q).mpr he
    funext r
    apply Polynomial.ext
    intro n
    change ((symbol A).mulVec (decode q) r).coeff n = (0 : R[X]).coeff n
    simp only [decoded_product_coeff, hf, Pi.zero_apply, coeff_zero]

private theorem zeroProductCoeff (A : MatrixCoeffs R m b s) (P : MatrixCoeffs R j s h)
    (hAP : symbol A * symbol P = 0) (r : Fin b) (c : Fin h) (k : ℕ) :
    (∑ l : Fin (m+1), ∑ a : Fin s, ∑ t : Fin (j+1),
      if l.val + t.val = k then A l r a * P t a c else 0) = 0 := by
  have eqn := congrArg (fun M : Matrix (Fin b) (Fin h) R[X] => (M r c).coeff k) hAP
  simp only [Matrix.mul_apply, symbol, Finset.mul_sum, Finset.sum_mul,
    monomial_mul_monomial, finset_sum_coeff, coeff_monomial, Matrix.zero_apply, coeff_zero] at eqn
  have swap (a : Fin s) :
      (∑ t : Fin (j+1), ∑ l : Fin (m+1), if l.val + t.val = k then A l r a * P t a c else 0) =
      ∑ l : Fin (m+1), ∑ t : Fin (j+1), if l.val + t.val = k then A l r a * P t a c else 0 :=
    Finset.sum_comm
  simp_rw [swap] at eqn
  rw [Finset.sum_comm]
  simpa [eq_comm] using eqn

/-- Polynomial matrix multiplication acts associatively on bilateral sequences.
    Here only its zero-product consequence is needed. -/
theorem convolve_of_symbol_mul_zero (A : MatrixCoeffs R m b s) (P : MatrixCoeffs R j s h)
    (hAP : symbol A * symbol P = 0) (v : Bilateral R h) :
    convolve A (convolve P v) = 0 := by
  classical
  funext n r
  let term (l : Fin (m+1)) (a : Fin s) (t : Fin (j+1)) (k : Fin (m+j+1))
      (c : Fin h) :=
    (if l.val + t.val = k.val then A l r a * P t a c else 0) * v (n - (k.val : ℤ)) c
  have pick (l : Fin (m+1)) (a : Fin s) (t : Fin (j+1)) (c : Fin h) :
      (∑ k : Fin (m+j+1), term l a t k c) =
      A l r a * (P t a c * v (n - (l.val : ℤ) - (t.val : ℤ)) c) := by
    let k₀ : Fin (m+j+1) := ⟨l.val + t.val, by
      have hl := l.isLt
      have ht := t.isLt
      omega⟩
    rw [Finset.sum_eq_single k₀]
    · have hshift : n - ((l.val + t.val : ℕ) : ℤ) = n - (l.val : ℤ) - (t.val : ℤ) := by omega
      simp only [term, k₀, if_pos rfl, if_true, hshift, mul_assoc]
    · intro k _ hk
      have hne : l.val + t.val ≠ k.val := by
        intro he
        apply hk
        exact Fin.ext he.symm
      simp [term, hne]
    · simp
  have moveC (l : Fin (m+1)) (a : Fin s) (t : Fin (j+1)) :
      (∑ c, ∑ k, term l a t k c) = ∑ k, ∑ c, term l a t k c := Finset.sum_comm
  have moveT (l : Fin (m+1)) (a : Fin s) :
      (∑ t, ∑ k, ∑ c, term l a t k c) = ∑ k, ∑ t, ∑ c, term l a t k c := Finset.sum_comm
  have moveA (l : Fin (m+1)) :
      (∑ a, ∑ k, ∑ t, ∑ c, term l a t k c) = ∑ k, ∑ a, ∑ t, ∑ c, term l a t k c :=
    Finset.sum_comm
  have moveL :
      (∑ l, ∑ k, ∑ a, ∑ t, ∑ c, term l a t k c) = ∑ k, ∑ l, ∑ a, ∑ t, ∑ c, term l a t k c :=
    Finset.sum_comm
  have outT (l : Fin (m+1)) (a : Fin s) (k : Fin (m+j+1)) :
      (∑ t, ∑ c, term l a t k c) = ∑ c, ∑ t, term l a t k c := Finset.sum_comm
  have outA (l : Fin (m+1)) (k : Fin (m+j+1)) :
      (∑ a, ∑ c, ∑ t, term l a t k c) = ∑ c, ∑ a, ∑ t, term l a t k c := Finset.sum_comm
  have outL (k : Fin (m+j+1)) :
      (∑ l, ∑ c, ∑ a, ∑ t, term l a t k c) = ∑ c, ∑ l, ∑ a, ∑ t, term l a t k c :=
    Finset.sum_comm
  change convolve A (convolve P v) n r = 0
  calc
    convolve A (convolve P v) n r = ∑ l, ∑ a, ∑ t, ∑ c, ∑ k, term l a t k c := by
      simp only [convolve, Finset.mul_sum, pick]
    _ = ∑ k, ∑ c, ∑ l, ∑ a, ∑ t, term l a t k c := by
      simp_rw [moveC, moveT, moveA, moveL, outT, outA, outL]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      apply Finset.sum_eq_zero
      intro c _
      simp only [term, ← Finset.sum_mul, zeroProductCoeff A P hAP, zero_mul]

/-- Full algebraic split used in the dimension descent. The hypotheses are precisely
    P v = H, absence of negative powers in H, and the polynomial identity A P = 0.
    No kernel equation for the remainder is assumed. -/
theorem laurent_remainder_and_equations (A : MatrixCoeffs R m b s) (P : MatrixCoeffs R j s h)
    (v : Bilateral R h) (H : Bilateral R s) (hPv : convolve P v = H)
    (hH : ∀ n, n < 0 → ∀ c, H n c = 0) (hAP : symbol A * symbol P = 0) :
    remainder P v = H - convolve P (nonnegative v) ∧
    SupportedIn (remainder P v) j ∧
    extend (truncate j (remainder P v)) = remainder P v ∧
    Equations A (truncate j (remainder P v)) := by
  have hs := remainder_support P v H hPv hH
  have decode := extend_truncate (remainder P v) hs
  refine ⟨remainder_eq_sub P v H hPv, hs, decode, (exact_equations A _).mp ?_⟩
  rw [decode]
  exact convolve_of_symbol_mul_zero A P hAP (negative v)

end AD470.LaurentSplit
