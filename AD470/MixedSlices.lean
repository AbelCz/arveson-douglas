import AD470.WienerMatrix
import AD470.LaurentSplit
import AD470.PowerSeriesWiener
import Mathlib.Algebra.MvPolynomial.Equiv

/-! Longitudinal slices of actual mixed Wiener elements. Both multiplication and
the norm estimate below use the concrete coefficient sums. -/

noncomputable section
open scoped BigOperators Matrix
namespace AD470.MixedSlices
open WienerRing WienerConvolution WienerMatrix LaurentSplit

abbrev Transverse (k : ℕ) := W (Fin k → ℕ)
abbrev Mixed (k : ℕ) := W (MixedIndex k)
variable {k j m s h b : ℕ}

def slice (f : Mixed k) (n : ℤ) : Transverse k :=
  WienerNeumann.pack (fun a => coeff f (n,a)) ((abs_coeff f).comp_injective
    (fun _ _ e => congrArg Prod.snd e))

@[simp] theorem coeff_slice (f : Mixed k) (n : ℤ) (a : Fin k → ℕ) :
    coeff (slice f n) a = coeff f (n,a) := rfl

theorem slice_norm_summable (f : Mixed k) : Summable (fun n => size (slice f n)) :=
  (abs_coeff f).prod

theorem norm_eq_slice_sum (f : Mixed k) : size f = ∑' n, size (slice f n) :=
  (abs_coeff f).tsum_prod

def sliceAdd (n : ℤ) : Mixed k →+ Transverse k where
  toFun := (slice · n)
  map_zero' := WienerRing.ext fun _ => rfl
  map_add' _ _ := WienerRing.ext fun _ => rfl

private def evalCoeff {S : Type*} (a : S) : W S →+ ℂ where
  toFun f := coeff f a
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Coefficient support in longitudinal powers 0 through length−1. -/
def InWindow (length : ℕ) (f : Mixed k) : Prop :=
  ∀ n, n < 0 ∨ (length : ℤ) ≤ n → ∀ a, coeff f (n,a) = 0

theorem slice_polynomial_mul (f g : Mixed k) (hf : InWindow (m+1) f) (n : ℤ) :
    slice (f*g) n = ∑ l : Fin (m+1), slice f l.val * slice g (n-(l.val : ℤ)) := by
  apply WienerRing.ext
  intro a
  change convolution (coeff f) (coeff g) (n,a) = evalCoeff a _
  rw [map_sum, mixed_polynomial_convolution (abs_coeff f) (abs_coeff g) hf]
  rfl

def matrixSlices (m : ℕ) (A : Matrix (Fin b) (Fin s) (Mixed k)) :
    MatrixCoeffs (Transverse k) m b s :=
  fun l r c => slice (A r c) l.val

def vectorSlices (v : Fin s → Mixed k) : Bilateral (Transverse k) s :=
  fun n c => slice (v c) n

theorem slice_mulVec (A : Matrix (Fin b) (Fin s) (Mixed k)) (v : Fin s → Mixed k)
    (hd : ∀ r c, InWindow (m+1) (A r c)) :
    vectorSlices (A.mulVec v) = convolve (matrixSlices m A) (vectorSlices v) := by
  funext n r
  change sliceAdd n (∑ c, A r c * v c) = _
  rw [map_sum]
  change (∑ c, slice (A r c * v c) n) = _
  simp_rw [slice_polynomial_mul _ _ (hd _ _)]
  exact Finset.sum_comm

def cut (D : Set ℤ) (f : Mixed k) : Mixed k :=
  WienerNeumann.pack ({p : MixedIndex k | p.1 ∈ D}.indicator (coeff f))
    ((restrict_summable_and_bound _ (abs_coeff f)).1)

@[simp] theorem coeff_cut (D : Set ℤ) (f : Mixed k) (p : MixedIndex k) :
    coeff (cut D f) p = ({q : MixedIndex k | q.1 ∈ D}.indicator (coeff f)) p := rfl

theorem cut_bound (D : Set ℤ) (f : Mixed k) : size (cut D f) ≤ size f :=
  (restrict_summable_and_bound _ (abs_coeff f)).2

def negPart (f : Mixed k) := cut {n | n < 0} f
def posPart (f : Mixed k) := cut {n | 0 ≤ n} f

theorem parts_add (f : Mixed k) : posPart f + negPart f = f := by
  classical
  apply WienerRing.ext
  rintro ⟨n,a⟩
  by_cases hn : 0 ≤ n
  · simp [posPart, negPart, Set.indicator, hn, not_lt.mpr hn]
  · simp [posPart, negPart, Set.indicator, hn, lt_of_not_ge hn]

theorem slice_negPart (v : Fin s → Mixed k) :
    vectorSlices (fun c => negPart (v c)) = negative (vectorSlices v) := by
  classical
  funext n c
  apply WienerRing.ext
  intro a
  by_cases hn : n < 0
  · simp [negative, vectorSlices, negPart, Set.indicator, hn]
  · simp [negative, vectorSlices, negPart, Set.indicator, hn]

def residual (P : Matrix (Fin s) (Fin h) (Mixed k)) (v : Fin h → Mixed k) : Fin s → Mixed k :=
  P.mulVec (fun c => negPart (v c))

theorem slice_residual (P : Matrix (Fin s) (Fin h) (Mixed k)) (v : Fin h → Mixed k)
    (hP : ∀ r c, InWindow (j+1) (P r c)) :
    vectorSlices (residual P v) = remainder (matrixSlices j P) (vectorSlices v) := by
  rw [residual, slice_mulVec _ _ hP, slice_negPart, remainder]

theorem window_norm (f : Mixed k) (length : ℕ)
    (hwin : ∀ n, n < 0 ∨ (length : ℤ) ≤ n → slice f n = 0) :
    size f = ∑ t : Fin length, size (slice f t.val) := by
  let e (t : Fin length) : ℤ := t.val
  have hi : Function.Injective e := fun _ _ he => Fin.ext (Int.natCast_inj.mp he)
  have hs : Function.support (fun n => size (slice f n)) ⊆ Set.range e := by
    intro n hn
    have hw : 0 ≤ n ∧ n < (length : ℤ) := by
      by_contra hnot
      exact hn (by change size (slice f n) = 0; rw [hwin n (by omega), size_zero])
    exact ⟨⟨n.toNat, by omega⟩, by change ((n.toNat : ℕ) : ℤ) = n; omega⟩
  rw [norm_eq_slice_sum, ← hi.tsum_eq hs, tsum_fintype]

theorem residual_norm (P : Matrix (Fin s) (Fin h) (Mixed k)) (v : Fin h → Mixed k) :
    vectorSize (residual P v) ≤ ∑ r, ∑ c, size (P r c) * size (v c) := by
  apply Finset.sum_le_sum
  intro r _
  refine (size_sum Finset.univ (fun c => P r c * negPart (v c))).trans ?_
  apply Finset.sum_le_sum
  intro c _
  exact (normOne_mul _ _).trans (mul_le_mul_of_nonneg_left (cut_bound _ _) (size_nonneg _))

theorem residual_split (P : Matrix (Fin s) (Fin h) (Mixed k)) (v : Fin h → Mixed k) :
    P.mulVec (fun c => posPart (v c)) + residual P v = P.mulVec v := by
  have eq : (fun c => posPart (v c)) + (fun c => negPart (v c)) = v := funext fun c => parts_add (v c)
  exact (Matrix.mulVec_add P _ _).symm.trans (congrArg P.mulVec eq)

/-- Concrete descent: the true Wiener remainder has exactly the j retained
    longitudinal coefficients, solves all j+m transverse equations and costs at
    most the original finite matrix-times-vector coefficient mass. -/
theorem residual_descent (A : Matrix (Fin b) (Fin s) (Mixed k))
    (P : Matrix (Fin s) (Fin h) (Mixed k)) (v : Fin h → Mixed k) (H : Fin s → Mixed k)
    (hA : ∀ r c, InWindow (m+1) (A r c)) (hP : ∀ r c, InWindow (j+1) (P r c))
    (hAP : A*P=0) (hPv : P.mulVec v=H) (hH : ∀ n, n<0 → ∀ c a, coeff (H c) (n,a)=0) :
    let Q := residual P v
    let q := truncate j (vectorSlices Q)
    P.mulVec (fun c => posPart (v c)) + Q = H ∧
    SupportedIn (vectorSlices Q) j ∧
    extend q = vectorSlices Q ∧
    Equations (matrixSlices m A) q ∧
    (∑ r, ∑ t : Fin j, size (q t r)) = vectorSize Q ∧
    (∑ r, ∑ t : Fin j, size (q t r)) ≤ ∑ r, ∑ c, size (P r c) * size (v c) := by
  let Q := residual P v
  let q := truncate j (vectorSlices Q)
  have hslice : convolve (matrixSlices j P) (vectorSlices v) = vectorSlices H :=
    (slice_mulVec P v hP).symm.trans (congrArg vectorSlices hPv)
  have pos (n : ℤ) (hn : n < 0) (c : Fin s) : vectorSlices H n c = 0 :=
    WienerRing.ext fun a => hH n hn c a
  have hwin : SupportedIn (vectorSlices Q) j := by
    rw [show vectorSlices Q = _ from slice_residual P v hP]
    exact remainder_support _ _ _ hslice pos
  have hdec : extend q = vectorSlices Q := extend_truncate _ hwin
  have actual : A.mulVec Q = 0 := by
    change A.mulVec (P.mulVec _) = 0
    rw [Matrix.mulVec_mulVec, hAP, Matrix.zero_mulVec]
  have hz : vectorSlices (0 : Fin b → Mixed k) = 0 := rfl
  have heq : Equations (matrixSlices m A) q := by
    apply (exact_equations _ _).mp
    rw [hdec, ← slice_mulVec A Q hA, actual, hz]
  have hn : (∑ r, ∑ t : Fin j, size (q t r)) = vectorSize Q := by
    apply Finset.sum_congr rfl
    intro r _
    exact (window_norm (Q r) j (fun n hn => hwin n hn r)).symm
  exact ⟨(residual_split P v).trans hPv, hwin, hdec, heq, hn, hn.le.trans (residual_norm P v)⟩

/-! The lower-dimensional polynomial matrix uses finitely supported transverse
exponents. The following maps implement the reindexing on actual Wiener rings. -/

def transverseIndex (k : ℕ) : (Fin k →₀ ℕ) ≃+ (Fin k → ℕ) := Finsupp.addEquivFunOnFinite

def toTaylor (k : ℕ) : Transverse k →+* W (Fin k →₀ ℕ) :=
  PowerSeriesWiener.push (transverseIndex k).symm.toAddMonoidHom (transverseIndex k).symm.injective

def fromTaylor (k : ℕ) : W (Fin k →₀ ℕ) →+* Transverse k :=
  PowerSeriesWiener.push (transverseIndex k).toAddMonoidHom (transverseIndex k).injective

theorem coeff_toTaylor (f : Transverse k) (a : Fin k →₀ ℕ) :
    coeff (toTaylor k f) a = coeff f (transverseIndex k a) := by
  have he := (transverseIndex k).symm.injective.extend_apply (coeff f) 0 (transverseIndex k a)
  simpa only [AddEquiv.symm_apply_apply] using he

theorem coeff_fromTaylor (f : W (Fin k →₀ ℕ)) (a : Fin k → ℕ) :
    coeff (fromTaylor k f) a = coeff f ((transverseIndex k).symm a) := by
  have he := (transverseIndex k).injective.extend_apply (coeff f) 0 ((transverseIndex k).symm a)
  simpa only [AddEquiv.apply_symm_apply] using he

theorem toTaylor_norm (f : Transverse k) : size (toTaylor k f) = size f :=
  PowerSeriesWiener.extend_norm _ (transverseIndex k).symm.injective _

def transverseEquiv (k : ℕ) : Transverse k ≃+* W (Fin k →₀ ℕ) :=
  RingEquiv.ofRingHom (toTaylor k) (fromTaylor k)
    (by ext f a; simp [coeff_toTaylor, coeff_fromTaylor])
    (by ext f a; simp [coeff_toTaylor, coeff_fromTaylor])

def mixedPoly (p : MvPolynomial (Fin (k+1)) ℂ) : Mixed k :=
  PowerSeriesWiener.toMixed k (PowerSeriesWiener.ofPolynomial _ p)

/-- The actual transverse slice of a polynomial is the polynomial coefficient in
    the first variable under the standard multivariate/univariate equivalence. -/
theorem slice_polynomial (p : MvPolynomial (Fin (k+1)) ℂ) (n : ℕ) :
    toTaylor k (slice (mixedPoly p) n) =
      PowerSeriesWiener.ofPolynomial _ ((MvPolynomial.finSuccEquiv ℂ k p).coeff n) := by
  apply WienerRing.ext
  intro a
  rw [coeff_toTaylor, coeff_slice]
  have ha : PowerSeriesWiener.positiveExponent k (a.cons n) =
      ((n : ℤ), transverseIndex k a) := by
    apply Prod.ext
    · change ((a.cons n 0 : ℕ) : ℤ) = n
      rw [Finsupp.cons_zero]
    · funext i
      exact Finsupp.cons_succ _ _ _
  rw [← ha, mixedPoly, PowerSeriesWiener.mixed_at_positive]
  exact (MvPolynomial.finSuccEquiv_coeff_coeff a p n).symm

theorem polynomial_window (p : MvPolynomial (Fin (k+1)) ℂ) (hp : p.totalDegree ≤ m) :
    InWindow (m+1) (mixedPoly p) := by
  intro n hn a
  by_cases hneg : n < 0
  · exact PowerSeriesWiener.mixed_at_negative _ _ _ hneg
  · obtain ⟨α,hα⟩ := (PowerSeriesWiener.positiveExponent_range k (n,a)).mpr (le_of_not_gt hneg)
    rw [← hα,mixedPoly,PowerSeriesWiener.mixed_at_positive]
    change MvPolynomial.coeff α p = 0
    by_contra hnz
    have hsum := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hnz)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hsum
    have hone : α 0 ≤ ∑ i, α i := Finset.single_le_sum (fun i _ => Nat.zero_le (α i)) (Finset.mem_univ 0)
    have he : (α 0 : ℤ) = n := congrArg Prod.fst hα
    omega

theorem slice_polynomial_degree (p : MvPolynomial (Fin (k+1)) ℂ) (n : ℕ) :
    ((MvPolynomial.finSuccEquiv ℂ k p).coeff n).totalDegree ≤ p.totalDegree := by
  by_cases hz : (MvPolynomial.finSuccEquiv ℂ k p).coeff n = 0
  · simp [hz]
  · have bound := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le p n hz
    omega

end AD470.MixedSlices
