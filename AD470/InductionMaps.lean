import AD470.SelectedResidual
import AD470.LocalKernel

noncomputable section
open scoped BigOperators Matrix
namespace AD470.InductionMaps
open WienerRing PowerSeriesWiener WienerConvolution WienerMatrix MixedSlices
open LocalKernel (Taylor)
open ChartPullback NodeChart

variable {k s h j : ℕ}

/-- Complex scalars in the bilateral ring are point masses at the origin. -/
instance mixedAlgebra (k : ℕ) : Algebra ℂ (Mixed k) := WienerRing.constantHom.toAlgebra

private theorem coeff_scalar_mul {S : Type*} [AddCommMonoid S] (z : ℂ) (f : W S) (i : S) :
    coeff (point 0 z * f) i = z * coeff f i := by
  classical
  let p : Fiber i := ⟨(0,i), by change 0+i=i; simp⟩
  rw [coeff_mul,convolution,tsum_eq_single p]
  · simp [p]
  · intro t ht
    by_cases he : t.val.1 = 0
    · exfalso
      apply ht
      apply Subtype.ext
      have ha : t.val.1 + t.val.2 = i := t.property
      exact Prod.ext he (by simpa [he] using ha)
    · simp [he]

theorem mixed_coeff_smul (z : ℂ) (f : Mixed k) (a : MixedIndex k) :
    coeff (z • f) a = z * coeff f a := by
  rw [Algebra.smul_def]
  exact coeff_scalar_mul z f a

def mixedLinear (k : ℕ) : Taylor (k+1) →ₗ[ℂ] Mixed k where
  toFun := toMixed k
  map_add' := map_add _
  map_smul' z f := by
    apply WienerRing.ext
    intro a
    by_cases ha : 0 ≤ a.1
    · obtain ⟨b,rfl⟩ := (positiveExponent_range k a).mpr ha
      rw [mixed_at_positive,LocalKernel.coeff_smul]
      exact ((mixed_coeff_smul z (toMixed k f) _).trans (by rw [mixed_at_positive])).symm
    · change coeff (toMixed k (z • f)) a = coeff (z • toMixed k f) a
      rw [mixed_at_negative _ _ _ (lt_of_not_ge ha),mixed_coeff_smul,
        mixed_at_negative _ _ _ (lt_of_not_ge ha),mul_zero]

def positive : Mixed k →ₗ[ℂ] Taylor (k+1) where
  toFun f := WienerNeumann.pack (fun a => coeff f (positiveExponent k a))
    ((abs_coeff f).comp_injective (positiveExponent_injective k))
  map_add' _ _ := WienerRing.ext fun _ => rfl
  map_smul' z f := by
    apply WienerRing.ext
    intro a
    rw [RingHom.id_apply,LocalKernel.coeff_smul]
    exact mixed_coeff_smul z f _

@[simp] theorem positive_coeff (f : Mixed k) (a) :
    coeff (positive f) a = coeff f (positiveExponent k a) := rfl

theorem mixed_positive (f : Mixed k) : toMixed k (positive f) = MixedSlices.posPart f := by
  classical
  apply WienerRing.ext
  intro x
  by_cases hx : 0 ≤ x.1
  · obtain ⟨a,ha⟩ := (positiveExponent_range k x).mpr hx
    rw [← ha,mixed_at_positive,positive_coeff,ha]
    simp [MixedSlices.posPart,Set.indicator,hx]
  · rw [mixed_at_negative _ _ _ (lt_of_not_ge hx)]
    simp [MixedSlices.posPart,Set.indicator,hx]

@[simp] theorem positive_toMixed (f : Taylor (k+1)) : positive (toMixed k f) = f :=
  WienerRing.ext (fun a => mixed_at_positive k f a)

theorem positive_size (f : Mixed k) : size (positive f) ≤ size f := by
  rw [← show size (toMixed k (positive f)) = size (positive f) from toMixed_norm .., mixed_positive]
  exact cut_bound _ _

def negativeLinear (k : ℕ) : Mixed k →ₗ[ℂ] Mixed k where
  toFun := MixedSlices.negPart
  map_add' f g := by
    classical
    apply WienerRing.ext
    intro x
    by_cases hx : x.1 < 0 <;> simp [MixedSlices.negPart,Set.indicator,hx]
  map_smul' z f := by
    classical
    apply WienerRing.ext
    intro x
    change coeff (MixedSlices.negPart (z • f)) x = coeff (z • MixedSlices.negPart f) x
    by_cases hx : x.1 < 0 <;> simp [mixed_coeff_smul,MixedSlices.negPart,Set.indicator,hx]

def pullLinear {z : Fin (k+1) → ℂ} (c : Chart z) {R ρ : ℝ} (fit : Fits R ρ) :
    Taylor (k+1) →ₗ[ℂ] Taylor (k+1) where
  toFun := pull c fit
  map_add' := map_add _
  map_smul' a f := by
    rw [Algebra.smul_def,map_mul,RingHom.id_apply,Algebra.smul_def]
    congr 1
    exact (WienerSubstitution.hom_polynomial _ _ (MvPolynomial.C a)).trans
      (congrArg (ofPolynomial _) ((MvPolynomial.aeval _).commutes a))

def onVector {E F : Type*} [AddCommMonoid E] [AddCommMonoid F] [Module ℂ E] [Module ℂ F]
    (n : ℕ) (T : E →ₗ[ℂ] F) : (Fin n → E) →ₗ[ℂ] (Fin n → F) :=
  LinearMap.pi (fun i => T.comp (LinearMap.proj i))

def liftLinear {z : Fin (k+1) → ℂ} (c : Chart z) {R ρ : ℝ} (fit : Fits R ρ)
    (L : (Fin s → Mixed k) →ₗ[Mixed k] (Fin h → Mixed k)) :
    (Fin s → Taylor (k+1)) →ₗ[ℂ] (Fin h → Mixed k) :=
  (L.restrictScalars ℂ).comp (onVector s ((mixedLinear k).comp (pullLinear c fit)))

def residualLinear (P : Matrix (Fin s) (Fin h) (Mixed k)) :
    (Fin h → Mixed k) →ₗ[ℂ] (Fin s → Mixed k) :=
  (P.mulVecLin.restrictScalars ℂ).comp (onVector h (negativeLinear k))

def sliceLinear (t : ℤ) : Mixed k →ₗ[ℂ] Taylor k where
  toFun f := toTaylor k (slice f t)
  map_add' f g := by
    apply WienerRing.ext
    intro a
    simp only [coeff_add,coeff_toTaylor,coeff_slice]
  map_smul' z f := by
    apply WienerRing.ext
    intro a
    simp only [RingHom.id_apply,LocalKernel.coeff_smul,coeff_toTaylor,coeff_slice,mixed_coeff_smul]

def packedLinear (j : ℕ) : (Fin s → Mixed k) →ₗ[ℂ] (Fin (s*j) → Taylor k) :=
  LinearMap.pi fun i =>
    let ct : Fin s × Fin j := finProdFinEquiv.symm i
    (sliceLinear ct.2.val).comp (LinearMap.proj ct.1)

theorem packedLinear_apply (Q : Fin s → Mixed k) :
    packedLinear j Q = FlattenedSystem.packInput (LaurentSplit.truncate j (vectorSlices Q)) := rfl

theorem positive_of_supported (Q : Fin s → Mixed k) (hw : LaurentSplit.SupportedIn (vectorSlices Q) j) :
    toMixed k ∘ (positive ∘ Q) = Q := by
  classical
  funext i
  rw [Function.comp_apply,Function.comp_apply,mixed_positive]
  apply WienerRing.ext
  rintro ⟨n,a⟩
  by_cases hn : 0 ≤ n
  · simp [MixedSlices.posPart,Set.indicator,hn]
  · have hz := congrArg (fun f => coeff f a) (hw n (Or.inl (lt_of_not_ge hn)) i)
    simp only [coeff_zero] at hz
    simp [MixedSlices.posPart,Set.indicator,hn,show coeff (Q i) (n,a)=0 from hz]

theorem positive_split (P : Matrix (Fin s) (Fin h) (Taylor (k+1)))
    (v : Fin h → Mixed k) (Q : Fin s → Mixed k) (H : Fin s → Taylor (k+1))
    (he : (P.map (toMixed k)).mulVec (MixedSlices.posPart ∘ v) + Q = toMixed k ∘ H) :
    P.mulVec (positive ∘ v) + positive ∘ Q = H := by
  funext i
  have hh := congrFun he i
  have hmap := (toMixed k).map_mulVec P (positive ∘ v) i
  have hco : toMixed k ∘ (positive ∘ v) = MixedSlices.posPart ∘ v := funext fun a => mixed_positive _
  rw [hco] at hmap
  change (P.map (toMixed k)).mulVec (MixedSlices.posPart ∘ v) i + Q i = toMixed k (H i) at hh
  rw [← hmap] at hh
  simpa only [map_add,positive_toMixed] using congrArg positive hh

end AD470.InductionMaps
