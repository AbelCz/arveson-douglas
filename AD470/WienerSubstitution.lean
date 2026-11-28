import AD470.ChartSubstitution
import AD470.PowerSeriesWiener

/-! Polynomial changes of variables on the entire positive Wiener algebra. -/

noncomputable section
open scoped BigOperators Topology
open AD470.WienerRing AD470.WienerConvolution AD470.WienerNeumann
open AD470.PowerSeriesWiener AD470.ChartSubstitution
namespace AD470.WienerSubstitution

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

abbrev Positive (σ : Type*) := W (σ →₀ ℕ)

variable (f : σ → MvPolynomial τ ℂ) (hf : ∀ i, coeffNorm (fun _ => 1) (f i) ≤ 1)

include hf in
private theorem coefficient_bounds (H : Positive σ) :
    (∀ b, Summable fun a => ‖coeff H a * MvPolynomial.coeff b (monomialImage f a)‖) ∧
    AbsolutelySummable (seriesCoefficient (coeff H) f) ∧
    normOne (seriesCoefficient (coeff H) f) ≤ normOne (coeff H) := by
  have h := series_substitution (r := fun _ => 1) (fun _ => zero_lt_one) (fun _ => 1)
    f hf (coeff H) (by simpa [weight] using abs_coeff H)
  simpa [AbsolutelySummable, normOne, weight] using h

/-- Substitute in each monomial and sum its Taylor coefficients absolutely. -/
def applySeries (H : Positive σ) : Positive τ :=
  pack (seriesCoefficient (coeff H) f) (coefficient_bounds f hf H).2.1

theorem coeff_applySeries (H : Positive σ) (b : τ →₀ ℕ) :
    coeff (applySeries f hf H) b = seriesCoefficient (coeff H) f b := rfl

theorem norm_applySeries_le (H : Positive σ) :
    normOne (coeff (applySeries f hf H)) ≤ normOne (coeff H) :=
  (coefficient_bounds f hf H).2.2

theorem applySeries_polynomial (p : MvPolynomial σ ℂ) :
    applySeries f hf (ofPolynomial σ p) = ofPolynomial τ (MvPolynomial.aeval f p) := by
  classical
  apply WienerRing.ext
  intro b
  change (∑' a, MvPolynomial.coeff a p * MvPolynomial.coeff b (monomialImage f a)) =
    MvPolynomial.coeff b (MvPolynomial.aeval f p)
  rw [tsum_eq_sum (s := p.support) (fun a ha => by
    have he := not_not.mp (mt MvPolynomial.mem_support_iff.mpr ha)
    simp [he])]
  conv_rhs => rw [p.as_sum, map_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  exact (MvPolynomial.coeff_C_mul _ _ _).symm

def additive : Positive σ →+ Positive τ where
  toFun := applySeries f hf
  map_zero' := by
    apply WienerRing.ext
    intro b
    simp [coeff_applySeries, seriesCoefficient]
  map_add' x y := by
    apply WienerRing.ext
    intro b
    simp only [coeff_add, coeff_applySeries, seriesCoefficient, add_mul]
    exact ((coefficient_bounds f hf x).1 b).of_norm.tsum_add
      ((coefficient_bounds f hf y).1 b).of_norm

local instance wienerNormedCommRing (S : Type*) [AddCommMonoid S] : NormedCommRing (W S) where
  __ := inferInstanceAs (CommRing (W S))
  __ := inferInstanceAs (MetricSpace (L1 S))
  norm := fun x => ‖(show L1 S from x)‖
  dist_eq := fun x y => dist_eq_norm (show L1 S from x) y
  norm_mul_le := fun a b => leftMultiply_norm a b

private theorem additive_continuous : Continuous (additive f hf) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub]
  exact (norm_eq_normOne (show L1 _ from additive f hf (x-y))).le.trans
    ((norm_applySeries_le f hf (x-y)).trans_eq (norm_eq_normOne (show L1 _ from x-y)).symm)

omit [Fintype σ] in
private theorem polynomials_dense : DenseRange (ofPolynomial σ) := by
  classical
  intro H
  let v : (σ →₀ ℕ) → Positive σ := fun a => lp.single 1 a (coeff H a)
  have hs : HasSum v H := lp.hasSum_single (p := 1) (by simp) (show L1 _ from H)
  apply isClosed_closure.mem_of_tendsto hs
  apply Filter.Eventually.of_forall
  intro s
  apply subset_closure
  refine ⟨∑ a ∈ s, MvPolynomial.monomial a (coeff H a), ?_⟩
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply WienerRing.ext
  intro b
  change MvPolynomial.coeff b (MvPolynomial.monomial a (coeff H a)) =
    lp.single (E := fun _ : σ →₀ ℕ => ℂ) 1 a (coeff H a) b
  by_cases h : b = a
  · subst b
    simp [lp.single_apply_self]
  · simp [MvPolynomial.coeff_monomial, Ne.symm h, lp.single_apply_ne _ _ _ h]

theorem applySeries_mul (H G : Positive σ) :
    applySeries f hf (H*G) = applySeries f hf H * applySeries f hf G := by
  apply polynomials_dense.induction_on₂ (p := fun H G =>
    applySeries f hf (H*G) = applySeries f hf H * applySeries f hf G) _ _ H G
  · exact isClosed_eq ((additive_continuous f hf).comp (continuous_fst.mul continuous_snd))
      (((additive_continuous f hf).comp continuous_fst).mul
       ((additive_continuous f hf).comp continuous_snd))
  · intro p q
    rw [← map_mul, applySeries_polynomial, map_mul, map_mul, applySeries_polynomial,
      applySeries_polynomial]

/-- Unital, contractive substitution homomorphism for arbitrary positive Wiener series. -/
def hom : Positive σ →+* Positive τ where
  __ := additive f hf
  map_mul' := applySeries_mul f hf
  map_one' := by simpa only [map_one] using applySeries_polynomial f hf 1

@[simp] theorem hom_polynomial (p : MvPolynomial σ ℂ) :
    hom f hf (ofPolynomial σ p) = ofPolynomial τ (MvPolynomial.aeval f p) :=
  applySeries_polynomial f hf p

theorem hom_contractive (H : Positive σ) :
    normOne (coeff (hom f hf H)) ≤ normOne (coeff H) := norm_applySeries_le f hf H

/-- The homomorphism commutes with scalar multiplication on the original complex lp spaces. -/
theorem hom_smul (c : ℂ) (H : Positive σ) :
    hom f hf (show L1 _ from c • (show L1 _ from H)) =
      (show L1 _ from c • (show L1 _ from hom f hf H)) := by
  apply WienerRing.ext
  intro b
  change (∑' a, (c * coeff H a) * MvPolynomial.coeff b (monomialImage f a)) =
    c * ∑' a, coeff H a * MvPolynomial.coeff b (monomialImage f a)
  simp_rw [mul_assoc]
  exact tsum_mul_left

omit [Fintype σ] [Fintype τ] in
/-- A contractive homomorphism of positive Wiener rings is uniquely determined
by its polynomial values, since finite Taylor polynomials are dense in ℓ¹. -/
theorem contractive_ext (F G : Positive σ →+* Positive τ)
    (hF : ∀ x, normOne (coeff (F x)) ≤ normOne (coeff x))
    (hG : ∀ x, normOne (coeff (G x)) ≤ normOne (coeff x))
    (hp : ∀ p, F (ofPolynomial σ p) = G (ofPolynomial σ p)) : F = G := by
  have hc (T : Positive σ →+* Positive τ)
      (hT : ∀ x, normOne (coeff (T x)) ≤ normOne (coeff x)) : Continuous T := by
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub]
    exact (norm_eq_normOne (show L1 _ from T (x-y))).le.trans
      ((hT _).trans_eq (norm_eq_normOne (show L1 _ from x-y)).symm)
  apply RingHom.ext
  intro x
  exact polynomials_dense.induction_on x (isClosed_eq (hc F hF) (hc G hG)) hp

end AD470.WienerSubstitution
