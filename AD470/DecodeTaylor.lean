import AD470.DecodeFrame

/-! Decoding a finite set of longitudinal coefficients inside the positive
Wiener algebra and restricting all coordinates by the same radius. -/

noncomputable section
open scoped BigOperators Matrix
namespace AD470.DecodeTaylor
open LocalKernel PowerSeriesWiener WienerRing MixedSlices LaurentSplit
open WienerMatrix (size)

variable {k j s h : ℕ}

/-- Include the transverse exponents with longitudinal exponent zero. -/
def lowerIndex (k : ℕ) : (Fin k →₀ ℕ) →+ (Fin (k+1) →₀ ℕ) where
  toFun a := a.cons 0
  map_zero' := Finsupp.cons_zero_zero
  map_add' a b := by
    ext i
    refine Fin.cases ?_ (fun m => ?_) i <;> simp

theorem lowerIndex_injective (k : ℕ) : Function.Injective (lowerIndex k) :=
  Finsupp.cons_right_injective _

def embed (k : ℕ) : Taylor k →+* Taylor (k+1) :=
  push (lowerIndex k) (lowerIndex_injective k)

theorem coeff_embed (f : Taylor k) (a : Fin k →₀ ℕ) (n : ℕ) :
    coeff (embed k f) (a.cons n) = if n = 0 then coeff f a else 0 := by
  by_cases hn : n = 0
  · subst n
    exact ((lowerIndex_injective k).extend_apply _ _ a).trans (if_pos rfl).symm
  · rw [if_neg hn]
    change (lowerIndex k : _ → _).extend (coeff f) 0 (a.cons n) = 0
    apply Function.extend_apply'
    rintro ⟨b,hb⟩
    apply hn
    simpa [lowerIndex] using (DFunLike.congr_fun hb 0).symm

@[simp] theorem size_embed (f : Taylor k) : size (embed k f) = size f :=
  extend_norm _ (lowerIndex_injective k) _

def embedLinear (k : ℕ) : Taylor k →ₗ[ℂ] Taylor (k+1) where
  toFun := embed k
  map_add' := map_add _
  map_smul' c f := by
    apply WienerRing.ext
    intro a
    change coeff (embed k (c • f)) a = coeff (c • embed k f) a
    rw [coeff_smul, ← Finsupp.cons_tail a, coeff_embed, coeff_embed, coeff_smul]
    split <;> simp_all

@[simp] theorem vectorSize_embed {d : ℕ} (v : Fin d → Taylor k) :
    LocalKernel.vectorSize (embed k ∘ v) = LocalKernel.vectorSize v :=
  Finset.sum_congr rfl (fun i _ => size_embed (v i))

/-- Apply the isometric complex-linear embedding to every output coefficient. -/
def embedVector (k h : ℕ) : (Fin h → Taylor k) →ₗ[ℂ] (Fin h → Taylor (k+1)) :=
  LinearMap.pi (fun a => (embedLinear k).comp (LinearMap.proj a))

@[simp] theorem embedVector_apply (u : Fin h → Taylor k) : embedVector k h u = embed k ∘ u := rfl

@[simp] theorem size_embedVector (u : Fin h → Taylor k) :
    LocalKernel.vectorSize (embedVector k h u) = LocalKernel.vectorSize u := vectorSize_embed u

theorem restrict_embed (r : Radius) (f : Taylor k) :
    restriction r (embed k f) = embed k (restriction r f) := by
  apply WienerRing.ext
  intro a
  rw [← Finsupp.cons_tail a, coeff_restriction, coeff_embed, coeff_embed, coeff_restriction,
    Fin.sum_univ_succ]
  simp only [Finsupp.cons_zero, Finsupp.cons_succ]
  split <;> simp_all [Finsupp.tail_apply]

theorem embed_polynomial (p : Poly k) :
    embed k (ofPolynomial _ p) = ofPolynomial _ (MvPolynomial.rename Fin.succ p) := by
  apply WienerRing.ext
  intro a
  rw [← Finsupp.cons_tail a, coeff_embed]
  change (if _ then MvPolynomial.coeff a.tail p else 0) = MvPolynomial.coeff _ _
  rw [← MvPolynomial.finSuccEquiv_coeff_coeff, DecodeFrame.finSucc_rename, Polynomial.coeff_C]
  split <;> simp_all

/-- One longitudinal monomial times a transverse Wiener element. -/
def shift (t : ℕ) (f : Taylor k) : Taylor (k+1) :=
  ofPolynomial _ ((MvPolynomial.X 0 : Poly (k+1)) ^ t) * embed k f

theorem coeff_shift (t : ℕ) (f : Taylor k) (a : Fin k →₀ ℕ) (n : ℕ) :
    coeff (shift t f) (a.cons n) = if n = t then coeff f a else 0 := by
  classical
  rw [← toFormal_coeff, shift, map_mul, formal_ofPolynomial]
  simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_pow,
    MvPolynomial.coe_X, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul,
    one_mul, toFormal_coeff]
  have hle : Finsupp.single 0 t ≤ a.cons n ↔ t ≤ n := by
    constructor
    · intro h
      simpa using h 0
    · intro h i
      refine Fin.cases ?_ (fun m => ?_) i <;> simp [h, Finsupp.single_apply, Ne.symm (Fin.succ_ne_zero _)]
  have hsub : a.cons n - Finsupp.single 0 t = a.cons (n-t) := by
    ext i
    refine Fin.cases ?_ (fun m => ?_) i <;> simp [Finsupp.single_apply, Ne.symm (Fin.succ_ne_zero _)]
  simp only [hle, hsub, coeff_embed]
  by_cases he : n = t
  · simp [he]
  · by_cases htn : t ≤ n
    · simp [he, htn, show n-t ≠ 0 by omega]
    · simp [he,htn]

/-- Isotropic restriction contributes one copy of the radius for each
longitudinal power, together with the ordinary transverse restriction. -/
theorem restrict_shift (r : Radius) (t : ℕ) (f : Taylor k) :
    restriction r (shift t f) = ((r.val : ℂ)^t) • shift t (restriction r f) := by
  apply WienerRing.ext
  intro a
  rw [coeff_restriction, coeff_smul, ← Finsupp.cons_tail a, coeff_shift, coeff_shift,
    coeff_restriction, Fin.sum_univ_succ]
  simp only [Finsupp.cons_zero, Finsupp.cons_succ]
  split <;> simp_all [Finsupp.tail_apply, pow_add, mul_assoc]

/-- Reassemble the packed sj transverse Taylor entries in s full-dimensional entries. -/
def decode (w : Fin (s*j) → Taylor k) (i : Fin s) : Taylor (k+1) :=
  ∑ t : Fin j, shift t.val (w (finProdFinEquiv (i,t)))

theorem coeff_decode (w : Fin (s*j) → Taylor k) (i : Fin s) (a : Fin k →₀ ℕ) (n : ℕ) :
    coeff (decode w i) (a.cons n) =
      if hn : n < j then coeff (w (finProdFinEquiv (i,⟨n,hn⟩))) a else 0 := by
  classical
  rw [← toFormal_coeff, decode, map_sum, map_sum]
  simp only [toFormal_coeff, coeff_shift]
  by_cases hn : n < j
  · rw [dif_pos hn, Finset.sum_eq_single (⟨n,hn⟩ : Fin j)]
    · simp
    · intro t _ ht
      exact if_neg (fun e => ht (Fin.ext e.symm))
    · simp
  · rw [dif_neg hn]
    apply Finset.sum_eq_zero
    intro t _
    have ht := t.isLt
    rw [if_neg (show n ≠ t.val by omega)]

private theorem mixed_cons (a : Fin k →₀ ℕ) (n : ℕ) :
    positiveExponent k (a.cons n) = ((n : ℤ), transverseIndex k a) := by
  apply Prod.ext
  · change ((a.cons n 0 : ℕ) : ℤ) = n
    rw [Finsupp.cons_zero]
  · funext i
    exact Finsupp.cons_succ _ _ _

theorem restrict_decode (r : Radius) (w : Fin (s*j) → Taylor k) (i : Fin s) :
    restriction r (decode w i) = ∑ t : Fin j, ((r.val : ℂ)^t.val) •
      shift t.val (restriction r (w (finProdFinEquiv (i,t)))) := by
  change (restrictHom _ r) (∑ t : Fin j, shift t.val (w (finProdFinEquiv (i,t)))) = _
  rw [map_sum]
  exact Finset.sum_congr rfl (fun t _ => restrict_shift r t.val _)

/-- These finitely many actual mixed slices recover the full positive residual. -/
theorem mixed_decode (Q : Fin s → Mixed k) (hw : SupportedIn (vectorSlices Q) j) (i : Fin s) :
    toMixed k (decode (FlattenedSystem.packInput (truncate j (vectorSlices Q))) i) = Q i := by
  apply WienerRing.ext
  intro p
  by_cases hp : p.1 < 0
  · rw [mixed_at_negative _ _ _ hp]
    exact (congrArg (fun f => coeff f p.2) (hw p.1 (Or.inl hp) i)).symm
  · obtain ⟨a,rfl⟩ := (positiveExponent_range k p).mpr (le_of_not_gt hp)
    rw [mixed_at_positive, ← Finsupp.cons_tail a, coeff_decode, mixed_cons]
    by_cases hn : a 0 < j
    · rw [dif_pos hn]
      simp only [FlattenedSystem.packInput, Equiv.symm_apply_apply, coeff_toTaylor]
      rfl
    · rw [dif_neg hn]
      exact (congrArg (fun f => coeff f (transverseIndex k a.tail))
        (hw ((a 0 : ℕ) : ℤ) (Or.inr (by exact_mod_cast Nat.le_of_not_gt hn)) i)).symm

/-- For any positive representative, its decoded retained slices agree exactly. -/
theorem decode_positive (Q : Fin s → Mixed k) (hw : SupportedIn (vectorSlices Q) j)
    (F : Fin s → Taylor (k+1)) (hF : toMixed k ∘ F = Q) :
    decode (FlattenedSystem.packInput (truncate j (vectorSlices Q))) = F := by
  funext i
  exact toMixed_injective _ ((mixed_decode Q hw i).trans (congrFun hF i).symm)

/-- The uniform transverse shrink applied to the lower frame also restricts its
decoded columns and the longitudinal powers in the original polydisk. -/
theorem decode_mulVec (r : Radius) (B : Matrix (Fin (s*j)) (Fin h) (Poly k))
    (u : Fin h → Taylor k) (w : Fin (s*j) → Taylor k)
    (hw : (B.map ((restrictHom k r).comp (ofPolynomial _))).mulVec u = restriction r ∘ w) :
    ((DecodeFrame.decodeMatrix B).map ((restrictHom (k+1) r).comp (ofPolynomial _))).mulVec
      (embed k ∘ u) = restriction r ∘ decode w := by
  classical
  let φ (d : ℕ) := (restrictHom d r).comp (ofPolynomial (Fin d))
  have rename (p : Poly k) :
      φ (k+1) (MvPolynomial.rename Fin.succ p) = embed k (φ k p) := by
    change restriction r (ofPolynomial _ (MvPolynomial.rename _ p)) = _
    rw [← embed_polynomial, restrict_embed]
    rfl
  let X (t : Fin j) := φ (k+1) ((MvPolynomial.X 0 : Poly (k+1)) ^ t.val)
  funext i
  change (∑ a, φ (k+1) (DecodeFrame.decodeMatrix B i a) * embed k (u a)) = _
  calc
    _ = ∑ a, ∑ t : Fin j, X t * embed k (φ k (B (finProdFinEquiv (i,t)) a) * u a) := by
      simp only [DecodeFrame.decodeMatrix, DecodeFrame.decodeColumn, map_sum, map_mul,
        Finset.sum_mul, rename, X, mul_assoc]
    _ = ∑ t : Fin j, X t * embed k (restriction r (w (finProdFinEquiv (i,t)))) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      have ht := congrFun hw (finProdFinEquiv (i,t))
      change (∑ a, φ k (B (finProdFinEquiv (i,t)) a) * u a) =
        restriction r (w (finProdFinEquiv (i,t))) at ht
      rw [← ht, map_sum, Finset.mul_sum]
    _ = _ := by
      change _ = (restrictHom (k+1) r) (∑ t : Fin j, shift t.val (w (finProdFinEquiv (i,t))))
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [shift, map_mul]
      change _ = X t * restriction r (embed k _)
      rw [restrict_embed]

/-- The reconstructed upper-dimensional frame represents the restriction of the
unique positive preimage of the original mixed residual. -/
theorem reconstruct_restricted (r : Radius) (B : Matrix (Fin (s*j)) (Fin h) (Poly k))
    (Q : Fin s → Mixed k) (hsupp : SupportedIn (vectorSlices Q) j)
    (F : Fin s → Taylor (k+1)) (hF : toMixed k ∘ F = Q) (u : Fin h → Taylor k)
    (hw : (B.map ((restrictHom k r).comp (ofPolynomial _))).mulVec u =
      restriction r ∘ FlattenedSystem.packInput (truncate j (vectorSlices Q))) :
    ((DecodeFrame.decodeMatrix B).map ((restrictHom (k+1) r).comp (ofPolynomial _))).mulVec
      (embed k ∘ u) = restriction r ∘ F := by
  rw [decode_mulVec r B u _ hw, decode_positive Q hsupp F hF]

end AD470.DecodeTaylor
