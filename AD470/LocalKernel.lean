import AD470.PowerSeriesWiener
import AD470.ChartSubstitution
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-! The uniform local-kernel claim in normalized polydisk coordinates.
A series on radius r is carried by its coefficients multiplied by r^|a|.
All products below are actual absolutely summable Cauchy convolutions. -/

noncomputable section
open scoped BigOperators Matrix
namespace AD470.LocalKernel

open WienerRing WienerConvolution PowerSeriesWiener

abbrev Poly (k : ℕ) := MvPolynomial (Fin k) ℂ
abbrev Taylor (k : ℕ) := W (Fin k →₀ ℕ)
abbrev Radius := Set.Ioc (0 : ℝ) 1

def unitRadius : Radius := ⟨1, zero_lt_one, le_rfl⟩

/-- Complex scalars are the constant power series. -/
instance (k : ℕ) : Algebra ℂ (Taylor k) :=
  ((ofPolynomial (Fin k)).comp MvPolynomial.C).toAlgebra

theorem coeff_smul {k : ℕ} (z : ℂ) (f : Taylor k) (a : Fin k →₀ ℕ) :
    WienerRing.coeff (z • f) a = z * WienerRing.coeff f a := by
  rw [← toFormal_coeff, Algebra.smul_def, map_mul]
  change MvPowerSeries.coeff ℂ a
    (toFormal (Fin k) (ofPolynomial (Fin k) (MvPolynomial.C z)) * _) = _
  rw [formal_ofPolynomial]
  change MvPowerSeries.coeff ℂ a
    (((MvPolynomial.C z : Poly k) : MvPowerSeries (Fin k) ℂ) * toFormal (Fin k) f) = _
  rw [MvPolynomial.coe_C, MvPowerSeries.coeff_C_mul, toFormal_coeff]

/-- The input series written on the unit disk in smaller, normalized coordinates. -/
def restriction {k : ℕ} (r : Radius) (f : Taylor k) : Taylor k :=
  WienerNeumann.pack (fun a => (r.val : ℂ) ^ (∑ i, a i) * WienerRing.coeff f a) (by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (abs_coeff f)
    intro a
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg r.property.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ r.property.1.le r.property.2))

@[simp] theorem coeff_restriction {k : ℕ} (r : Radius) (f : Taylor k) (a : Fin k →₀ ℕ) :
    WienerRing.coeff (restriction r f) a = (r.val : ℂ) ^ (∑ i, a i) * WienerRing.coeff f a := rfl

@[simp] theorem restriction_one {k : ℕ} (f : Taylor k) : restriction unitRadius f = f := by
  ext a
  simp [unitRadius]

theorem formal_restriction {k : ℕ} (r : Radius) (f : Taylor k) :
    toFormal (Fin k) (restriction r f) =
      MvPowerSeries.rescale (fun _ : Fin k => (r.val : ℂ)) (toFormal (Fin k) f) := by
  apply MvPowerSeries.ext
  intro a
  rw [MvPowerSeries.coeff_rescale, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finset.prod_pow_eq_pow_sum]
  rfl

/-- The equalities on smaller polydisks respect both addition and multiplication. -/
def restrictHom (k : ℕ) (r : Radius) : Taylor k →+* Taylor k where
  toFun := restriction r
  map_zero' := (toFormal_injective _) (by simp [formal_restriction])
  map_one' := (toFormal_injective _) (by simp [formal_restriction])
  map_add' _ _ := (toFormal_injective _) (by simp [formal_restriction])
  map_mul' _ _ := (toFormal_injective _) (by simp [formal_restriction])

/-- Evaluation after restriction is evaluation of the same original function
at the scaled point. This termwise identity holds in particular for |z_i|≤1. -/
theorem evaluation_restriction {k : ℕ} (r : Radius) (f : Taylor k) (z : Fin k → ℂ) :
    (∑' a, WienerRing.coeff (restriction r f) a * ChartSubstitution.monomialValue z a) =
      ∑' a, WienerRing.coeff f a * ChartSubstitution.monomialValue (fun i => (r.val : ℂ)*z i) a := by
  apply tsum_congr
  intro a
  simp only [coeff_restriction, ChartSubstitution.monomialValue, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

theorem evaluation_absolutely_summable {k : ℕ} (f : Taylor k) (z : Fin k → ℂ)
    (hz : ∀ i, ‖z i‖ ≤ 1) :
    Summable (fun a => ‖WienerRing.coeff f a * ChartSubstitution.monomialValue z a‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (abs_coeff f)
  intro a
  rw [norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  simp only [ChartSubstitution.monomialValue, norm_prod, norm_pow]
  exact Finset.prod_le_one (fun _ _ => pow_nonneg (norm_nonneg _) _) (fun i _ => pow_le_one₀
    (norm_nonneg _) (hz i))

/-- Exact norm of the restricted series in ordinary, unscaled coefficients. -/
theorem size_restriction {k : ℕ} (r : Radius) (f : Taylor k) :
    normOne (WienerRing.coeff (restriction r f)) =
      ∑' a, ‖WienerRing.coeff f a‖ * r.val ^ (∑ i, a i) := by
  apply tsum_congr
  intro a
  rw [coeff_restriction, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg r.property.1.le, mul_comm]

/-- Each normalized output vector recovers unique ordinary Taylor coefficients
on its positive radius; the weighted norm is exactly the unit-radius norm. -/
def unscaledCoeff {k : ℕ} (r : Radius) (g : Taylor k) (a : Fin k →₀ ℕ) : ℂ :=
  WienerRing.coeff g a / (r.val : ℂ) ^ (∑ i, a i)

theorem size_unscaledCoeff {k : ℕ} (r : Radius) (g : Taylor k) :
    (∑' a, ‖unscaledCoeff r g a‖ * r.val ^ (∑ i, a i)) = normOne (WienerRing.coeff g) := by
  apply tsum_congr
  intro a
  simp [unscaledCoeff, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg r.property.1.le,
    ne_of_gt r.property.1]

def vectorSize {k s : ℕ} (H : Fin s → Taylor k) : ℝ :=
  ∑ i, normOne (WienerRing.coeff (H i))

def polynomialColumnSize {k s : ℕ} (P : Fin s → Poly k) : ℝ :=
  ∑ i, ChartSubstitution.coeffNorm (fun _ => 1) (P i)

abbrev Inputs {k b s : ℕ} (A : Matrix (Fin b) (Fin s) (Poly k)) :=
  LinearMap.ker ((A.map (ofPolynomial (Fin k))).mulVecLin.restrictScalars ℂ)

/-- Fixed matrix interface. The polynomial list and bounded linear coefficient
operator are both chosen before any individual kernel input. -/
def HasFrame {k b s : ℕ} (A : Matrix (Fin b) (Fin s) (Poly k))
    (L N : ℕ) (C : ℝ) (r : Radius) : Prop :=
  ∃ n ≤ N, ∃ P : Matrix (Fin s) (Fin n) (Poly k),
    A * P = 0 ∧ (∀ i j, (P i j).totalDegree ≤ L) ∧
    (∀ j, polynomialColumnSize (fun i => P i j) ≤ C) ∧
    ∃ T : Inputs A →ₗ[ℂ] (Fin n → Taylor k),
      ∀ H, vectorSize (T H) ≤ C * vectorSize H.val ∧
        (P.map ((restrictHom k r).comp (ofPolynomial (Fin k)))).mulVec (T H) =
          restriction r ∘ H.val

/-- Exact quantifier order in the uniform coefficient-algebra claim. -/
def UniformClaim (k m b s : ℕ) : Prop :=
  ∃ L N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ r : Radius,
    ∀ A : Matrix (Fin b) (Fin s) (Poly k),
      (∀ i j, (A i j).totalDegree ≤ m) → HasFrame A L N C r

/-- For the zero row map use the identity columns and read the input components. -/
theorem zero_matrix (k b s : ℕ) :
    HasFrame (0 : Matrix (Fin b) (Fin s) (Poly k)) 0 s 1 unitRadius := by
  classical
  refine ⟨s, le_rfl, 1, Matrix.zero_mul _, ?_, ?_, (Inputs _).subtype, ?_⟩
  · intro i j
    by_cases hij : i=j <;> simp [Matrix.one_apply, hij]
  · intro j
    simp [polynomialColumnSize, Matrix.one_apply, apply_ite (ChartSubstitution.coeffNorm (fun _ => 1))]
  · intro H
    constructor
    · simp
    · rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
      funext i
      simp

/-- A full rational column rank leaves no kernel in the positive Wiener ring.
Cancellation takes place in ordinary power series. -/
theorem input_zero_of_full_rank {k b s : ℕ} (A : Matrix (Fin b) (Fin s) (Poly k))
    (hrank : (A.map (algebraMap _ (FractionRing (Poly k)))).rank = s)
    (H : Inputs A) : H.val = 0 := by
  let φ := algebraMap (Poly k) (FractionRing (Poly k))
  let B := A.map φ
  let P : Matrix (Fin s) (Fin 0) (FractionRing (Poly k)) := 0
  let J : Matrix (Fin 0) (Fin s) (FractionRing (Poly k)) := 0
  have hi := RationalKernelIdentity.span_from_minor B P J (by simp [P])
    (by simp [Matrix.det_isEmpty]) (by simpa using hrank)
  let I : Matrix (Fin s) (Fin s) (Poly k) := 1
  obtain ⟨V,hV⟩ := RationalKernelIdentity.rational_row_factor B (I.map φ) (by
    intro x hx
    obtain ⟨u, hu⟩ := hi x hx
    have he : x = 0 := by simpa [P] using hu.symm
    simp [he])
  have cert := RationalKernelIdentity.clear_row_factor A I V hV
  let ψ := ofPolynomial (Fin k)
  have hzero := RationalKernelIdentity.cancel_in_domain ψ (ofPolynomial_injective _)
    A I cert H.val H.property
  change ((1 : Matrix (Fin s) (Fin s) (Poly k)).map ψ).mulVec H.val = 0 at hzero
  rwa [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec] at hzero

theorem full_column_rank {k b s : ℕ} (A : Matrix (Fin b) (Fin s) (Poly k))
    (hrank : (A.map (algebraMap _ (FractionRing (Poly k)))).rank = s) :
    HasFrame A 0 s 1 unitRadius := by
  classical
  refine ⟨0, Nat.zero_le _, 0, Matrix.mul_zero _, ?_, ?_, 0, ?_⟩
  · exact fun _ j => Fin.elim0 j
  · exact fun j => Fin.elim0 j
  · intro H
    have hz := input_zero_of_full_rank A hrank H
    constructor
    · simp [vectorSize, hz, normOne]
    · funext i
      simp [Matrix.mulVec, dotProduct, hz]

theorem uniform_empty_rows (k m s : ℕ) : UniformClaim k m 0 s := by
  refine ⟨0, s, 1, zero_le_one, unitRadius, ?_⟩
  intro A _
  have ha : A = 0 := Subsingleton.elim _ _
  rw [ha]
  exact zero_matrix k 0 s

theorem uniform_empty_columns (k m b : ℕ) : UniformClaim k m b 0 := by
  refine ⟨0, 0, 1, zero_le_one, unitRadius, ?_⟩
  intro A _
  have ha : A = 0 := Subsingleton.elim _ _
  rw [ha]
  exact zero_matrix k b 0

end AD470.LocalKernel
