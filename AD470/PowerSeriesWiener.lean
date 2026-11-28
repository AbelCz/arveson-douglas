import AD470.WienerRing
import AD470.RationalKernelIdentity

/-! The two faithful realizations of the positive Wiener coefficient ring:
ordinary formal power series and extension by zero to a bilateral exponent. -/

noncomputable section
open scoped BigOperators
open AD470.WienerConvolution AD470.WienerRing
namespace AD470.PowerSeriesWiener

variable {S T : Type*}

/-- Finite antidiagonals are exactly the addition fibers in the Cauchy product. -/
theorem convolution_antidiagonal [AddCommMonoid S] [Finset.HasAntidiagonal S]
    (f g : S → ℂ) (n : S) :
    convolution f g n = ∑ p ∈ Finset.antidiagonal n, f p.1 * g p.2 := by
  classical
  let e : ↥(Finset.antidiagonal n) ≃ Fiber n :=
    Equiv.subtypeEquivRight (fun _ => Finset.mem_antidiagonal)
  unfold convolution
  rw [← e.tsum_eq, tsum_fintype]
  exact Finset.sum_coe_sort (Finset.antidiagonal n) (fun p => f p.1 * g p.2)

/-- An absolutely summable positive family, read as an ordinary power series in
    precisely the same monomials. Multiplication agrees on every coefficient. -/
def toFormal (σ : Type*) : W (σ →₀ ℕ) →+* MvPowerSeries σ ℂ where
  toFun f := WienerRing.coeff f
  map_zero' := rfl
  map_one' := by
    classical
    apply MvPowerSeries.ext
    intro n
    change WienerRing.coeff 1 n = MvPowerSeries.coeff ℂ n 1
    rw [coeff_one, MvPowerSeries.coeff_one]
    simp [delta]
  map_add' _ _ := rfl
  map_mul' f g := by
    classical
    apply MvPowerSeries.ext
    intro n
    rw [MvPowerSeries.coeff_mul]
    exact convolution_antidiagonal (WienerRing.coeff f) (WienerRing.coeff g) n

@[simp] theorem toFormal_coeff {σ : Type*} (f : W (σ →₀ ℕ)) (n : σ →₀ ℕ) :
    MvPowerSeries.coeff ℂ n (toFormal σ f) = WienerRing.coeff f n := rfl

theorem toFormal_injective (σ : Type*) : Function.Injective (toFormal σ) := by
  intro f g h
  exact WienerRing.ext fun n => congrArg (MvPowerSeries.coeff ℂ n) h

/-- Positive Wiener coefficients have no zero divisors by their faithful
    representation in ordinary formal series. -/
instance positive_noZeroDivisors (σ : Type*) : NoZeroDivisors (W (σ →₀ ℕ)) :=
  (toFormal_injective σ).noZeroDivisors _ (map_zero _) (map_mul _)

/-- The image subring consists of exactly the power series whose coefficient
    norms have a finite unconditional sum. -/
theorem mem_formal_range {σ : Type*} (F : MvPowerSeries σ ℂ) :
    F ∈ (toFormal σ).range ↔ AbsolutelySummable (fun n => MvPowerSeries.coeff ℂ n F) := by
  constructor
  · rintro ⟨f, rfl⟩
    exact abs_coeff f
  · intro h
    exact ⟨WienerNeumann.pack F h, rfl⟩

/-- Push a coefficient family along an injective additive exponent map, inserting
    zero at every exponent outside its range. -/
def zeroExtend (e : S → T) (f : S → ℂ) : T → ℂ := Function.extend e f 0

private theorem extend_at (e : S → T) (he : Function.Injective e) (f : S → ℂ) (x : S) :
    zeroExtend e f (e x) = f x := he.extend_apply _ _ _

private theorem extend_outside (e : S → T) (f : S → ℂ) {y : T} (hy : y ∉ Set.range e) :
    zeroExtend e f y = 0 := Function.extend_apply' _ _ _ hy

private theorem extend_support (e : S → T) (f : S → ℂ) :
    Function.support (zeroExtend e f) ⊆ Set.range e := by
  intro y hy
  by_contra hn
  exact hy (extend_outside e f hn)

theorem extend_summable_iff (e : S → T) (he : Function.Injective e) (f : S → ℂ) :
    AbsolutelySummable (zeroExtend e f) ↔ AbsolutelySummable f := by
  have hout (y : T) (hy : y ∉ Set.range e) : ‖zeroExtend e f y‖ = 0 := by
    rw [extend_outside e f hy, norm_zero]
  simpa only [AbsolutelySummable, Function.comp_def, extend_at e he] using
    (he.summable_iff hout).symm

theorem extend_norm (e : S → T) (he : Function.Injective e) (f : S → ℂ) :
    normOne (zeroExtend e f) = normOne f := by
  have hs : Function.support (fun y => ‖zeroExtend e f y‖) ⊆ Set.range e := by
    intro y hy
    by_contra hn
    exact hy (by
      change ‖zeroExtend e f y‖ = 0
      rw [extend_outside e f hn, norm_zero])
  simpa only [normOne, extend_at e he] using (he.tsum_eq hs).symm

variable [AddCommMonoid S] [AddCommMonoid T]

private def fiberMap (e : S →+ T) (n : S) (p : Fiber n) : Fiber (e n) :=
  ⟨(e p.val.1, e p.val.2), (map_add e p.val.1 p.val.2).symm.trans (congrArg e p.property)⟩

private theorem fiberMap_injective (e : S →+ T) (he : Function.Injective e) (n : S) :
    Function.Injective (fiberMap e n) := by
  intro a b eq
  exact Subtype.ext (Prod.ext (he (congrArg (fun p : Fiber (e n) => p.val.1) eq))
    (he (congrArg (fun p : Fiber (e n) => p.val.2) eq)))

theorem extend_convolution (e : S →+ T) (he : Function.Injective e) (f g : S → ℂ) :
    convolution (zeroExtend e f) (zeroExtend e g) = zeroExtend e (convolution f g) := by
  funext y
  by_cases hy : y ∈ Set.range e
  · obtain ⟨n,rfl⟩ := hy
    let term (p : Fiber (e n)) := zeroExtend e f p.val.1 * zeroExtend e g p.val.2
    have hs : Function.support term ⊆ Set.range (fiberMap e n) := by
      intro p hp
      have h₁ : p.val.1 ∈ Set.range e := by
        by_contra hn
        exact hp (by simp [term, extend_outside e f hn])
      have h₂ : p.val.2 ∈ Set.range e := by
        by_contra hn
        exact hp (by simp [term, extend_outside e g hn])
      obtain ⟨x,hx⟩ := h₁
      obtain ⟨z,hz⟩ := h₂
      have hn : x+z = n := he (by rw [map_add,hx,hz]; exact p.property)
      exact ⟨⟨(x,z),hn⟩, Subtype.ext (Prod.ext hx hz)⟩
    rw [extend_at e he]
    calc
      convolution (zeroExtend e f) (zeroExtend e g) (e n) = ∑' p, term p := rfl
      _ = ∑' p : Fiber n, term (fiberMap e n p) := ((fiberMap_injective e he n).tsum_eq hs).symm
      _ = convolution f g n := by simp only [term, fiberMap, extend_at e he, convolution]
  · rw [extend_outside e _ hy]
    unfold convolution
    have hz (p : Fiber y) : zeroExtend e f p.val.1 * zeroExtend e g p.val.2 = 0 := by
      by_cases h₁ : p.val.1 ∈ Set.range e
      · obtain ⟨x,hx⟩ := h₁
        have h₂ : p.val.2 ∉ Set.range e := by
          rintro ⟨z,hz⟩
          exact hy ⟨x+z, by rw [map_add,hx,hz]; exact p.property⟩
        rw [extend_outside e g h₂, mul_zero]
      · rw [extend_outside e f h₁, zero_mul]
    simp only [hz, tsum_zero]

private def pushArray (e : S →+ T) (he : Function.Injective e) (f : W S) : W T :=
  WienerNeumann.pack (zeroExtend e (WienerRing.coeff f)) ((extend_summable_iff e he _).mpr (abs_coeff f))

def push (e : S →+ T) (he : Function.Injective e) : W S →+* W T where
  toFun := pushArray e he
  map_zero' := by
    apply WienerRing.ext
    intro y
    change zeroExtend e (WienerRing.coeff 0) y = 0
    by_cases h : y ∈ Set.range e
    · obtain ⟨x,rfl⟩ := h
      rw [extend_at e he, coeff_zero]
    · exact extend_outside _ _ h
  map_one' := by
    classical
    apply WienerRing.ext
    intro y
    change zeroExtend e (WienerRing.coeff 1) y = WienerRing.coeff 1 y
    rw [coeff_one, coeff_one]
    by_cases h : y ∈ Set.range e
    · obtain ⟨x,rfl⟩ := h
      rw [extend_at e he]
      have eh : e x = 0 ↔ x = 0 := ⟨fun hx => he (hx.trans (map_zero e).symm), fun hx => by simp [hx]⟩
      simp only [delta, eh]
    · have hn : y ≠ 0 := fun hz => h ⟨0,(map_zero e).trans hz.symm⟩
      simp [extend_outside e _ h, delta, hn]
  map_add' f g := by
    apply WienerRing.ext
    intro y
    change zeroExtend e (WienerRing.coeff (f+g)) y =
      zeroExtend e (WienerRing.coeff f) y + zeroExtend e (WienerRing.coeff g) y
    by_cases h : y ∈ Set.range e
    · obtain ⟨x,rfl⟩ := h
      simp only [extend_at e he, coeff_add]
    · simp only [extend_outside e _ h, add_zero]
  map_mul' f g := by
    apply WienerRing.ext
    intro y
    exact (congrFun (extend_convolution e he (WienerRing.coeff f) (WienerRing.coeff g)) y).symm

/-- Use the first variable as the longitudinal exponent, leaving all other
    exponents nonnegative and in their original order. -/
def positiveExponent (k : ℕ) : (Fin (k+1) →₀ ℕ) →+ MixedIndex k where
  toFun a := ((a 0 : ℤ), fun j => a j.succ)
  map_zero' := rfl
  map_add' _ _ := Prod.ext (Int.natCast_add _ _) rfl

theorem positiveExponent_injective (k : ℕ) : Function.Injective (positiveExponent k) := by
  intro a b eqn
  apply Finsupp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Int.natCast_inj.mp (congrArg Prod.fst eqn)
  · exact congrFun (congrArg Prod.snd eqn) j

theorem positiveExponent_range (k : ℕ) (p : MixedIndex k) :
    p ∈ Set.range (positiveExponent k) ↔ 0 ≤ p.1 := by
  constructor
  · rintro ⟨a,rfl⟩
    exact Int.natCast_nonneg _
  · intro hp
    let a : Fin (k+1) →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.cons (α := fun _ : Fin (k+1) => ℕ) p.1.toNat p.2)
    refine ⟨a,Prod.ext ?_ ?_⟩
    · change ((Fin.cons (α := fun _ : Fin (k+1) => ℕ) p.1.toNat p.2 0 : ℕ) : ℤ) = p.1
      rw [Fin.cons_zero]
      omega
    · funext i
      change Fin.cons (α := fun _ : Fin (k+1) => ℕ) p.1.toNat p.2 i.succ = p.2 i
      rw [Fin.cons_succ]

def toMixed (k : ℕ) : W (Fin (k+1) →₀ ℕ) →+* W (MixedIndex k) :=
  push (positiveExponent k) (positiveExponent_injective k)

theorem mixed_at_positive (k : ℕ) (f : W (Fin (k+1) →₀ ℕ)) (a : Fin (k+1) →₀ ℕ) :
    WienerRing.coeff (toMixed k f) (positiveExponent k a) = WienerRing.coeff f a :=
  extend_at _ (positiveExponent_injective k) _ _

theorem mixed_at_negative (k : ℕ) (f : W (Fin (k+1) →₀ ℕ)) (p : MixedIndex k) (hp : p.1 < 0) :
    WienerRing.coeff (toMixed k f) p = 0 :=
  extend_outside _ _ (fun h => (not_le_of_lt hp) ((positiveExponent_range k p).mp h))

theorem toMixed_injective (k : ℕ) : Function.Injective (toMixed k) := by
  intro f g he
  apply WienerRing.ext
  intro n
  simpa only [mixed_at_positive] using congrArg (fun F => WienerRing.coeff F (positiveExponent k n)) he

theorem toMixed_norm (k : ℕ) (f : W (Fin (k+1) →₀ ℕ)) :
    normOne (WienerRing.coeff (toMixed k f)) = normOne (WienerRing.coeff f) :=
  extend_norm _ (positiveExponent_injective k) _

/-- Conversely, every mixed Wiener element supported in nonnegative longitudinal
    exponents is the zero extension of an actual positive Wiener element. -/
theorem mem_mixed_range (k : ℕ) (F : W (MixedIndex k)) :
    F ∈ (toMixed k).range ↔ ∀ p, p.1 < 0 → WienerRing.coeff F p = 0 := by
  constructor
  · rintro ⟨f,rfl⟩ p hp
    exact mixed_at_negative k f p hp
  · intro hneg
    let f : W (Fin (k+1) →₀ ℕ) := WienerNeumann.pack (fun a => WienerRing.coeff F (positiveExponent k a))
      ((abs_coeff F).comp_injective (positiveExponent_injective k))
    refine ⟨f,WienerRing.ext (fun p => ?_)⟩
    by_cases h : 0 ≤ p.1
    · obtain ⟨a,rfl⟩ := (positiveExponent_range k p).mpr h
      exact mixed_at_positive k f a
    · rw [mixed_at_negative k f p (lt_of_not_ge h), hneg p (lt_of_not_ge h)]

private def polynomialArray {σ : Type*} (p : MvPolynomial σ ℂ) : W (σ →₀ ℕ) :=
  WienerNeumann.pack (fun a => MvPolynomial.coeff a p) (by
    apply summable_of_finite_support
    apply p.support.finite_toSet.subset
    intro a ha
    apply MvPolynomial.mem_support_iff.mpr
    intro hz
    exact ha (by simp [hz]))

private theorem formal_polynomialArray {σ : Type*} (p : MvPolynomial σ ℂ) :
    toFormal σ (polynomialArray p) = MvPolynomial.coeToMvPowerSeries.ringHom p := by
  apply MvPowerSeries.ext
  intro n
  exact (MvPolynomial.coeff_coe p n).symm

/-- The ordinary polynomial embeds by its own finite coefficient list. -/
def ofPolynomial (σ : Type*) : MvPolynomial σ ℂ →+* W (σ →₀ ℕ) where
  toFun := polynomialArray
  map_zero' := (toFormal_injective σ) (by simp only [formal_polynomialArray, map_zero])
  map_one' := (toFormal_injective σ) (by simp only [formal_polynomialArray, map_one])
  map_add' f g := (toFormal_injective σ) (by simp only [formal_polynomialArray, map_add])
  map_mul' f g := (toFormal_injective σ) (by simp only [formal_polynomialArray, map_mul])

theorem formal_ofPolynomial {σ : Type*} (p : MvPolynomial σ ℂ) :
    toFormal σ (ofPolynomial σ p) = MvPolynomial.coeToMvPowerSeries.ringHom p :=
  formal_polynomialArray p

theorem ofPolynomial_injective (σ : Type*) : Function.Injective (ofPolynomial σ) := by
  intro p q he
  apply MvPolynomial.coe_injective σ ℂ
  simpa only [formal_ofPolynomial, MvPolynomial.coeToMvPowerSeries.ringHom_apply] using
    congrArg (toFormal σ) he

/-- On individual monomials the positive and mixed maps are exactly the
    expected point masses, including the constant and coordinate generators. -/
theorem toMixed_ofPolynomial_monomial (k : ℕ) (n : Fin (k+1) →₀ ℕ) (c : ℂ) :
    toMixed k (ofPolynomial _ (MvPolynomial.monomial n c)) = point (positiveExponent k n) c := by
  classical
  apply WienerRing.ext
  intro p
  by_cases hp : 0 ≤ p.1
  · obtain ⟨m,rfl⟩ := (positiveExponent_range k p).mpr hp
    rw [mixed_at_positive, coeff_point]
    change MvPolynomial.coeff m (MvPolynomial.monomial n c) = _
    simp only [MvPolynomial.coeff_monomial, (positiveExponent_injective k).eq_iff, eq_comm (a := n) (b := m)]
  · rw [mixed_at_negative k _ p (lt_of_not_ge hp), coeff_point]
    have hn : p ≠ positiveExponent k n := fun he => hp
      ((positiveExponent_range k p).mp ⟨n,he.symm⟩)
    simp [hn]

/-- Specialization of adjugate reconstruction to the two actual coefficient
    embeddings. The ordinary formal-series numerator identity and a genuine
    mixed determinant inverse suffice even though the mixed ring has zero divisors. -/
theorem reconstruct_mixed {k s h : ℕ}
    (P : Matrix (Fin s) (Fin h) (W (Fin (k+1) →₀ ℕ)))
    (J : Matrix (Fin h) (Fin s) (W (Fin (k+1) →₀ ℕ)))
    (H : Fin s → W (Fin (k+1) →₀ ℕ))
    (hnum : ((RationalKernelIdentity.defect P J).map (toFormal (Fin (k+1)))).mulVec
      (toFormal (Fin (k+1)) ∘ H) = 0) (u : W (MixedIndex k))
    (hu : u * (J.map (toMixed k) * P.map (toMixed k)).det = 1) :
    (P.map (toMixed k)).mulVec
      (u • (J.map (toMixed k) * P.map (toMixed k)).adjugate.mulVec
        ((J.map (toMixed k)).mulVec (toMixed k ∘ H))) = toMixed k ∘ H :=
  RationalKernelIdentity.reconstruct_in_target _ (toFormal_injective _) _ P J H hnum u hu

/-- Concrete kernel reconstruction from the original polynomial rank and minor
    data, a faithful positive chart, and a certified mixed determinant inverse.
    The kernel section H itself is an arbitrary absolutely summable positive array. -/
theorem reconstruct_polynomial_kernel {k s h b : ℕ}
    (A : Matrix (Fin b) (Fin s) (RationalKernelIdentity.Poly (k+1)))
    (P : Matrix (Fin s) (Fin h) (RationalKernelIdentity.Poly (k+1)))
    (J : Matrix (Fin h) (Fin s) (RationalKernelIdentity.Poly (k+1)))
    (hAP : A*P=0) (hminor : (J*P).det ≠ 0)
    (hrank : (A.map (algebraMap _ (FractionRing (RationalKernelIdentity.Poly (k+1))))).rank + h = s)
    (φ : RationalKernelIdentity.Poly (k+1) →+* W (Fin (k+1) →₀ ℕ)) (hφ : Function.Injective φ)
    (H : Fin s → W (Fin (k+1) →₀ ℕ)) (hH : (A.map φ).mulVec H = 0) (u : W (MixedIndex k))
    (hu : u * ((J.map φ).map (toMixed k) * (P.map φ).map (toMixed k)).det = 1) :
    ((P.map φ).map (toMixed k)).mulVec
      (u • ((J.map φ).map (toMixed k) * (P.map φ).map (toMixed k)).adjugate.mulVec
        (((J.map φ).map (toMixed k)).mulVec (toMixed k ∘ H))) = toMixed k ∘ H := by
  let R := RationalKernelIdentity.Poly (k+1)
  let f := algebraMap R (FractionRing R)
  have hz : A.map f * P.map f = 0 := by
    rw [← Matrix.map_mul, hAP, Matrix.map_zero _ (map_zero f)]
  have hd : (J.map f * P.map f).det ≠ 0 := by
    rw [← Matrix.map_mul]
    change (f.mapMatrix (J*P)).det ≠ 0
    rw [← RingHom.map_det]
    exact fun he => hminor (IsFractionRing.injective R (FractionRing R) (he.trans (map_zero f).symm))
  have hspan := RationalKernelIdentity.span_from_minor (A.map f) (P.map f) (J.map f) hz hd hrank
  have cert := RationalKernelIdentity.cleared_defect (FractionRing R) A P J hspan
  have hraw := RationalKernelIdentity.cancel_in_domain φ hφ A _ cert H hH
  rw [RationalKernelIdentity.map_defect] at hraw
  apply reconstruct_mixed (P.map φ) (J.map φ) H _ u hu
  funext i
  rw [← (toFormal (Fin (k+1))).map_mulVec, hraw]
  exact map_zero _

end AD470.PowerSeriesWiener
