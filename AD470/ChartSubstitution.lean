import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Absolute coefficient sums and changes of variables in finite polydisks. -/

noncomputable section
namespace AD470.ChartSubstitution

open scoped BigOperators Matrix
open MvPolynomial

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

/-- Radius weight of a monomial in a polydisk with individual radii. -/
def weight (r : σ → ℝ) (a : σ →₀ ℕ) : ℝ := ∏ i, (r i) ^ (a i)

theorem weight_nonneg {r : σ → ℝ} (hr : ∀ i, 0 ≤ r i) (a : σ →₀ ℕ) : 0 ≤ weight r a :=
  Finset.prod_nonneg fun i _ => pow_nonneg (hr i) _

@[simp] theorem weight_zero (r : σ → ℝ) : weight r 0 = 1 := by simp [weight]

theorem weight_add (r : σ → ℝ) (a b : σ →₀ ℕ) :
    weight r (a + b) = weight r a * weight r b := by simp [weight, pow_add, Finset.prod_mul_distrib]

/-- Finite weighted absolute coefficient sum of a complex polynomial. -/
def coeffNorm (r : σ → ℝ) (p : MvPolynomial σ ℂ) : ℝ :=
  ∑ a ∈ p.support, ‖MvPolynomial.coeff a p‖ * weight r a

theorem coeffNorm_nonneg {r : σ → ℝ} (hr : ∀ i, 0 ≤ r i) (p : MvPolynomial σ ℂ) :
    0 ≤ coeffNorm r p := Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (weight_nonneg hr _)

private theorem norm_on_support {r : σ → ℝ} (p : MvPolynomial σ ℂ)
    (S : Finset (σ →₀ ℕ)) (h : p.support ⊆ S) :
    coeffNorm r p = ∑ a ∈ S, ‖MvPolynomial.coeff a p‖ * weight r a :=
  Finset.sum_subset h fun _ _ ha => by
    have hz := not_not.mp (mt MvPolynomial.mem_support_iff.mpr ha)
    simp [hz]

@[simp] theorem coeffNorm_zero (r : σ → ℝ) : coeffNorm r (0 : MvPolynomial σ ℂ) = 0 := by
  simp [coeffNorm]

theorem coeffNorm_add_le {r : σ → ℝ} (hr : ∀ i, 0 ≤ r i) (p q : MvPolynomial σ ℂ) :
    coeffNorm r (p + q) ≤ coeffNorm r p + coeffNorm r q := by
  classical
  rw [norm_on_support (p+q) _ MvPolynomial.support_add,
    norm_on_support p _ (Finset.subset_union_left (s₂ := q.support)),
    norm_on_support q _ (Finset.subset_union_right (s₁ := p.support)), ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  rw [← add_mul, MvPolynomial.coeff_add]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (weight_nonneg hr a)

theorem coeffNorm_sum_le {ι : Type*} {r : σ → ℝ} (hr : ∀ i, 0 ≤ r i)
    (s : Finset ι) (p : ι → MvPolynomial σ ℂ) :
    coeffNorm r (∑ i ∈ s, p i) ≤ ∑ i ∈ s, coeffNorm r (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (coeffNorm_add_le hr _ _).trans (add_le_add_left ih _)

@[simp] theorem coeffNorm_monomial (r : σ → ℝ) (a : σ →₀ ℕ) (c : ℂ) :
    coeffNorm r (MvPolynomial.monomial a c) = ‖c‖ * weight r a := by
  classical
  by_cases hc : c = 0 <;> simp [coeffNorm, MvPolynomial.support_monomial, hc]

@[simp] theorem coeffNorm_C (r : σ → ℝ) (c : ℂ) : coeffNorm r (MvPolynomial.C c) = ‖c‖ := by
  change coeffNorm r (MvPolynomial.monomial 0 c) = _
  rw [coeffNorm_monomial, weight_zero, mul_one]

@[simp] theorem coeffNorm_one (r : σ → ℝ) : coeffNorm r (1 : MvPolynomial σ ℂ) = 1 := by
  simpa using coeffNorm_C r 1

/-- Finite convolution of two polynomial coefficient arrays. -/
theorem finite_convolution {σ : Type*} (p q : MvPolynomial σ ℂ) :
    p * q = ∑ a ∈ p.support, ∑ b ∈ q.support,
      MvPolynomial.monomial (a+b) (MvPolynomial.coeff a p * MvPolynomial.coeff b q) := by
  conv_lhs => rw [p.as_sum, q.as_sum]
  simp only [Finset.sum_mul, Finset.mul_sum, MvPolynomial.monomial_mul]
  exact Finset.sum_comm

theorem coeffNorm_mul_le {r : σ → ℝ} (hr : ∀ i, 0 ≤ r i) (p q : MvPolynomial σ ℂ) :
    coeffNorm r (p*q) ≤ coeffNorm r p * coeffNorm r q := by
  rw [finite_convolution]
  refine (coeffNorm_sum_le hr _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support,
        coeffNorm r (MvPolynomial.monomial (a+b) (MvPolynomial.coeff a p * MvPolynomial.coeff b q)) :=
      Finset.sum_le_sum fun _ _ => coeffNorm_sum_le hr _ _
    _ = _ := by
      simp only [coeffNorm_monomial, weight_add, norm_mul]
      unfold coeffNorm
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring

theorem coeffNorm_pow_le {r : σ → ℝ} (hr : ∀ i, 0 ≤ r i) (p : MvPolynomial σ ℂ) (n : ℕ) :
    coeffNorm r (p^n) ≤ coeffNorm r p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (coeffNorm_mul_le hr _ _).trans (mul_le_mul_of_nonneg_right ih (coeffNorm_nonneg hr p))

theorem coeffNorm_prod_le {ι : Type*} {r : σ → ℝ} (hr : ∀ i, 0 ≤ r i)
    (s : Finset ι) (p : ι → MvPolynomial σ ℂ) :
    coeffNorm r (∏ i ∈ s, p i) ≤ ∏ i ∈ s, coeffNorm r (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (coeffNorm_mul_le hr _ _).trans (mul_le_mul_of_nonneg_left ih (coeffNorm_nonneg hr _))

/-- Substitution is contractive when the norm of each coordinate image fits
its source radius. The estimate has no dependence on the input degree. -/
theorem coeffNorm_substitute_le {r : τ → ℝ} (hr : ∀ i, 0 ≤ r i)
    (R : σ → ℝ) (f : σ → MvPolynomial τ ℂ) (hf : ∀ i, coeffNorm r (f i) ≤ R i)
    (p : MvPolynomial σ ℂ) :
    coeffNorm r (MvPolynomial.aeval f p) ≤ coeffNorm R p := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (coeffNorm_sum_le hr _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  refine (coeffNorm_mul_le hr _ _).trans ?_
  change coeffNorm r (MvPolynomial.C _) * _ ≤ _
  rw [coeffNorm_C]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (coeffNorm_prod_le hr _ _).trans (Finset.prod_le_prod
    (fun _ _ => coeffNorm_nonneg hr _) (fun i _ => ?_))
  exact (coeffNorm_pow_le hr _ _).trans (pow_le_pow_left₀ (coeffNorm_nonneg hr _) (hf i) _)

theorem coeffNorm_X (r : σ → ℝ) (i : σ) : coeffNorm r (MvPolynomial.X i) = r i := by
  classical
  change coeffNorm r (MvPolynomial.monomial (Finsupp.single i 1) 1) = _
  rw [coeffNorm_monomial, norm_one, one_mul, weight]
  rw [Finset.prod_eq_single i]
  · simp
  · intro b _ hbi
    rw [Finsupp.single_eq_of_ne hbi.symm, pow_zero]
  · simp

/-- Coordinate polynomials of a linear change with row matrix M. -/
def linearCoordinates (M : Matrix σ τ ℂ) (i : σ) : MvPolynomial τ ℂ :=
  ∑ j, MvPolynomial.C (M i j) * MvPolynomial.X j

omit [Fintype σ] in
theorem linear_coordinate_bound {r : τ → ℝ} (hr : ∀ j, 0 ≤ r j) (M : Matrix σ τ ℂ) (i : σ) :
    coeffNorm r (linearCoordinates M i) ≤ ∑ j, ‖M i j‖ * r j := by
  apply (coeffNorm_sum_le hr _ _).trans
  apply Finset.sum_le_sum
  intro j _
  simpa only [coeffNorm_C, coeffNorm_X] using
    coeffNorm_mul_le hr (MvPolynomial.C (M i j)) (MvPolynomial.X j)

theorem linear_chart_contractive {r : τ → ℝ} (hr : ∀ j, 0 ≤ r j)
    (R : σ → ℝ) (M : Matrix σ τ ℂ) (hM : ∀ i, (∑ j, ‖M i j‖ * r j) ≤ R i)
    (p : MvPolynomial σ ℂ) :
    coeffNorm r (MvPolynomial.aeval (linearCoordinates M) p) ≤ coeffNorm R p :=
  coeffNorm_substitute_le hr R _ (fun i => (linear_coordinate_bound hr M i).trans (hM i)) p

omit [Fintype σ] in
theorem linear_chart_eval (M : Matrix σ τ ℂ) (x : τ → ℂ) (p : MvPolynomial σ ℂ) :
    MvPolynomial.eval x (MvPolynomial.aeval (linearCoordinates M) p) = MvPolynomial.eval (M *ᵥ x) p := by
  have he (i) : MvPolynomial.aeval x (linearCoordinates M i) = (M *ᵥ x) i := by
    simp [linearCoordinates, Matrix.mulVec, dotProduct]
  change MvPolynomial.aeval x (MvPolynomial.bind₁ (linearCoordinates M) p) = MvPolynomial.aeval (M *ᵥ x) p
  rw [MvPolynomial.aeval_bind₁, show (fun i => MvPolynomial.aeval x (linearCoordinates M i)) =
    M *ᵥ x from funext he]

theorem linear_chart_totalDegree_le (M : Matrix σ τ ℂ) (p : MvPolynomial σ ℂ) :
    (MvPolynomial.aeval (linearCoordinates M) p).totalDegree ≤ p.totalDegree := by
  have hc (i) : (linearCoordinates M i).totalDegree ≤ 1 := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro j _
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  conv_lhs => rw [p.as_sum, map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro a ha
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  change (MvPolynomial.C _).totalDegree + _ ≤ _
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finset_prod _ _).trans ?_
  calc
    _ ≤ ∑ i, a i := Finset.sum_le_sum fun i _ =>
      (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (a i) (hc i))
    _ ≤ _ := by
      have h := MvPolynomial.le_totalDegree ha
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h

theorem polynomial_dilation_bound {K : ℝ} (hK : 1 ≤ K) {L : ℕ}
    (p : MvPolynomial σ ℂ) (hL : p.totalDegree ≤ L) :
    coeffNorm (fun _ => K) p ≤ K ^ L * coeffNorm (fun _ => 1) p := by
  unfold coeffNorm
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  have hdeg : ∑ i, a i ≤ L := by
    have hd := (MvPolynomial.le_totalDegree ha).trans hL
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hd
  simp only [weight, Finset.prod_pow_eq_pow_sum, one_pow, Finset.prod_const_one, mul_one]
  rw [mul_comm (K ^ L)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK hdeg) (norm_nonneg (MvPolynomial.coeff a p))

/-- On the unit polydisk a linear chart with absolute row sums at most K
costs K^L on columns of degree at most L. -/
theorem linear_chart_degree_bound (M : Matrix σ τ ℂ) {K : ℝ} (hK : 1 ≤ K)
    (hrow : ∀ i, (∑ j, ‖M i j‖) ≤ K) {L : ℕ} (p : MvPolynomial σ ℂ) (hL : p.totalDegree ≤ L) :
    coeffNorm (fun _ => 1) (MvPolynomial.aeval (linearCoordinates M) p) ≤
      K ^ L * coeffNorm (fun _ => 1) p := by
  refine (linear_chart_contractive (fun _ => zero_le_one) (fun _ => K) M (fun i => ?_) p).trans
    (polynomial_dilation_bound hK p hL)
  simpa using hrow i

/-- Polynomial image of one Taylor monomial under the chosen substitution. -/
def monomialImage (f : σ → MvPolynomial τ ℂ) (a : σ →₀ ℕ) := ∏ i, (f i) ^ (a i)

theorem monomialImage_bound {r : τ → ℝ} (hr : ∀ i, 0 ≤ r i)
    (R : σ → ℝ) (f : σ → MvPolynomial τ ℂ) (hf : ∀ i, coeffNorm r (f i) ≤ R i)
    (a : σ →₀ ℕ) : coeffNorm r (monomialImage f a) ≤ weight R a := by
  refine (coeffNorm_prod_le hr _ _).trans (Finset.prod_le_prod
    (fun _ _ => coeffNorm_nonneg hr _) (fun i _ => ?_))
  exact (coeffNorm_pow_le hr _ _).trans (pow_le_pow_left₀ (coeffNorm_nonneg hr _) (hf i) _)

/-- Coefficient at b of the substituted Taylor series. -/
def seriesCoefficient (c : (σ →₀ ℕ) → ℂ) (f : σ → MvPolynomial τ ℂ) (b : τ →₀ ℕ) :=
  ∑' a, c a * MvPolynomial.coeff b (monomialImage f a)

/-- For positive target radii all substituted coefficients converge absolutely.
The resulting series has weighted absolute coefficient sum at most the input
sum, uniformly in the substitution and without a degree cutoff. -/
theorem series_substitution {r : τ → ℝ} (hr : ∀ j, 0 < r j)
    (R : σ → ℝ) (f : σ → MvPolynomial τ ℂ) (hf : ∀ i, coeffNorm r (f i) ≤ R i)
    (c : (σ →₀ ℕ) → ℂ) (hc : Summable (fun a => ‖c a‖ * weight R a)) :
    (∀ b, Summable fun a => ‖c a * MvPolynomial.coeff b (monomialImage f a)‖) ∧
    Summable (fun b => ‖seriesCoefficient c f b‖ * weight r b) ∧
    (∑' b, ‖seriesCoefficient c f b‖ * weight r b) ≤ ∑' a, ‖c a‖ * weight R a := by
  classical
  let mass (p : (σ →₀ ℕ) × (τ →₀ ℕ)) :=
    ‖c p.1 * MvPolynomial.coeff p.2 (monomialImage f p.1)‖ * weight r p.2
  have hpos (b : τ →₀ ℕ) : 0 < weight r b := Finset.prod_pos fun j _ => pow_pos (hr j) _
  have hm (p) : 0 ≤ mass p := mul_nonneg (norm_nonneg _) (hpos _).le
  have hz (a b) (hb : b ∉ (monomialImage f a).support) : mass (a,b) = 0 := by
    have he := not_not.mp (mt MvPolynomial.mem_support_iff.mpr hb)
    simp [mass, he]
  have hs (a) : Summable (fun b => mass (a,b)) := summable_of_ne_finset_zero (fun b hb => hz a b hb)
  have hrow (a) : (∑' b, mass (a,b)) = ‖c a‖ * coeffNorm r (monomialImage f a) := by
    rw [tsum_eq_sum (fun b hb => hz a b hb)]
    simp only [mass, coeffNorm, Finset.mul_sum, norm_mul, mul_assoc]
  have hbound a : (∑' b, mass (a,b)) ≤ ‖c a‖ * weight R a := by
    rw [hrow]
    exact mul_le_mul_of_nonneg_left (monomialImage_bound (fun i => (hr i).le) R f hf a) (norm_nonneg _)
  have htot : Summable fun a => ∑' b, mass (a,b) :=
    Summable.of_nonneg_of_le (fun a => tsum_nonneg (fun b => hm (a,b))) hbound hc
  have hall : Summable mass := (summable_prod_of_nonneg hm).mpr ⟨hs, htot⟩
  have habs (b) : Summable fun a => ‖c a * MvPolynomial.coeff b (monomialImage f a)‖ :=
    (summable_mul_right_iff (hpos b).ne').mp (hall.prod_symm.prod_factor b)
  have hcol (b) : ‖seriesCoefficient c f b‖ * weight r b ≤ ∑' a, mass (a,b) := by
    change _ ≤ ∑' a, _ * weight r b
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (habs b)) (hpos b).le
  have htot' : Summable fun b => ∑' a, mass (a,b) :=
    ((summable_prod_of_nonneg (fun p => hm (p.2,p.1))).mp hall.prod_symm).2
  have hout := Summable.of_nonneg_of_le (fun b => mul_nonneg (norm_nonneg _) (hpos b).le) hcol htot'
  refine ⟨habs, hout, (hout.tsum_le_tsum hcol htot').trans ?_⟩
  have hcomm : (∑' a, ∑' b, mass (a,b)) = ∑' b, ∑' a, mass (a,b) :=
    (Summable.tsum_comm (f := fun a b => mass (a,b)) hall).symm
  exact hcomm.symm.le.trans (htot.tsum_le_tsum hbound hc)

/-- Value of a Taylor monomial at a complex point. -/
def monomialValue (z : σ → ℂ) (a : σ →₀ ℕ) : ℂ := ∏ i, z i ^ (a i)

private theorem monomialValue_le {z : σ → ℂ} {r : σ → ℝ} (hz : ∀ i, ‖z i‖ ≤ r i)
    (a : σ →₀ ℕ) : ‖monomialValue z a‖ ≤ weight r a := by
  simp only [monomialValue, norm_prod, norm_pow, weight]
  exact Finset.prod_le_prod (fun _ _ => pow_nonneg (norm_nonneg _) _)
    (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hz i) _)

theorem eval_as_tsum (p : MvPolynomial σ ℂ) (z : σ → ℂ) :
    MvPolynomial.eval z p = ∑' a, MvPolynomial.coeff a p * monomialValue z a := by
  rw [tsum_eq_sum (s := p.support) (fun a ha => by
    have he := not_not.mp (mt MvPolynomial.mem_support_iff.mpr ha)
    simp [he])]
  conv_lhs => rw [p.as_sum, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

/-- The coefficient sum for a substituted series evaluates to the original
series evaluated at its coordinate images on the closed target polydisk. -/
theorem series_substitution_eval {r : τ → ℝ} {z : τ → ℂ} (hz : ∀ j, ‖z j‖ ≤ r j)
    (R : σ → ℝ) (f : σ → MvPolynomial τ ℂ) (hf : ∀ i, coeffNorm r (f i) ≤ R i)
    (c : (σ →₀ ℕ) → ℂ) (hc : Summable (fun a => ‖c a‖ * weight R a)) :
    (∑' b, seriesCoefficient c f b * monomialValue z b) =
      ∑' a, c a * monomialValue (fun i => MvPolynomial.eval z (f i)) a := by
  classical
  let T (p : (σ →₀ ℕ) × (τ →₀ ℕ)) :=
    c p.1 * MvPolynomial.coeff p.2 (monomialImage f p.1) * monomialValue z p.2
  have hzero (a b) (hb : b ∉ (monomialImage f a).support) : ‖T (a,b)‖ = 0 := by
    have he := not_not.mp (mt MvPolynomial.mem_support_iff.mpr hb)
    simp [T, he]
  have hs (a) : Summable (fun b => ‖T (a,b)‖) := summable_of_ne_finset_zero (hzero a)
  have hbound (a) : (∑' b, ‖T (a,b)‖) ≤ ‖c a‖ * weight R a := by
    rw [tsum_eq_sum (hzero a)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (monomialImage_bound (fun j => (norm_nonneg _).trans (hz j)) R f hf a) (norm_nonneg _))
    unfold coeffNorm
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b _
    simp only [T, norm_mul, mul_assoc]
    gcongr
    exact monomialValue_le hz b
  have ht := Summable.of_nonneg_of_le (fun a => tsum_nonneg (fun b => norm_nonneg (T (a,b)))) hbound hc
  have hT : Summable T :=
    ((summable_prod_of_nonneg (fun p => norm_nonneg (T p))).mpr ⟨hs, ht⟩).of_norm
  calc
    _ = ∑' b, ∑' a, T (a,b) := by
      apply tsum_congr
      intro b
      exact (tsum_mul_right).symm
    _ = ∑' a, ∑' b, T (a,b) := Summable.tsum_comm (f := fun a b => T (a,b)) hT
    _ = _ := by
      apply tsum_congr
      intro a
      change (∑' b, c a * MvPolynomial.coeff b (monomialImage f a) * monomialValue z b) = _
      simp_rw [mul_assoc]
      rw [tsum_mul_left, ← eval_as_tsum]
      simp [monomialImage, monomialValue]

/-- A unitary change of basis represented by its Euclidean row vectors. -/
def unitaryRows {k : ℕ} (U : EuclideanSpace ℂ (Fin k) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin k)) :
    Matrix (Fin k) (Fin k) ℂ := fun i j => U (EuclideanSpace.single i 1) j

theorem unitary_row_bounds {k : ℕ}
    (U : EuclideanSpace ℂ (Fin k) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin k)) (i : Fin k) :
    (∀ j, ‖unitaryRows U i j‖ ≤ 1) ∧ ∑ j, ‖unitaryRows U i j‖ ≤ Real.sqrt k := by
  let v := U (EuclideanSpace.single i 1)
  have hv : ‖v‖ = 1 := by simp [v, EuclideanSpace.norm_single]
  constructor
  · intro j
    exact (PiLp.norm_apply_le v j).trans_eq hv
  · have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin k => (1 : ℝ)) (fun j => ‖v j‖)
    rw [← EuclideanSpace.norm_eq, hv] at h
    simpa [unitaryRows, v] using h

/-- Shrinking the longitudinal and transverse coordinates pays exactly the
degree-independent row bound R + kρ for the (k+1)-variable forward chart. -/
theorem unitary_rectangular_contraction {k : ℕ}
    (U : EuclideanSpace ℂ (Fin (k+1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (k+1)))
    {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 ≤ ρ) (hfit : R + k*ρ ≤ 1)
    (p : MvPolynomial (Fin (k+1)) ℂ) :
    coeffNorm (Fin.cons R (fun _ : Fin k => ρ))
      (MvPolynomial.aeval (linearCoordinates (unitaryRows U)) p) ≤ coeffNorm (fun _ => 1) p := by
  apply linear_chart_contractive (Fin.cases hR (fun _ => hρ))
  intro i
  obtain ⟨hentry, _⟩ := unitary_row_bounds U i
  calc
    _ ≤ ∑ j, Fin.cons (α := fun _ => ℝ) R (fun _ : Fin k => ρ) j := Finset.sum_le_sum fun j _ => by
      exact mul_le_of_le_one_left (Fin.cases hR (fun _ => hρ) j) (hentry j)
    _ ≤ 1 := by simpa [Fin.sum_univ_succ] using hfit

/-- A common input radius δ maps into target radius L when δ√k ≤ L.
Applied to the inverse unitary this is the pullback estimate for coefficients. -/
theorem unitary_common_contraction {k : ℕ}
    (U : EuclideanSpace ℂ (Fin k) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin k))
    {δ L : ℝ} (hδ : 0 ≤ δ) (hfit : Real.sqrt k * δ ≤ L) (p : MvPolynomial (Fin k) ℂ) :
    coeffNorm (fun _ => δ) (MvPolynomial.aeval (linearCoordinates (unitaryRows U)) p) ≤
      coeffNorm (fun _ => L) p := by
  apply linear_chart_contractive (fun _ => hδ)
  intro i
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right (unitary_row_bounds U i).2 hδ).trans hfit

end AD470.ChartSubstitution
