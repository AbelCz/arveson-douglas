import AD470.GaussianDivision
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.MvPolynomial

/-! The normalized complex Gaussian, its exact Taylor monomial moments, and
the factorial coefficient norms of complex polynomials. -/

noncomputable section
open scoped BigOperators ComplexConjugate NNReal ENNReal
open MeasureTheory Real Set
namespace AD470.GaussianMoments

def density₁ (z : ℂ) : ℝ := Real.exp (-‖z‖^2) / Real.pi

def term (a b : ℕ) (z : ℂ) : ℂ := (density₁ z : ℂ) * (z^a * conj (z^b))

private theorem radial (n : ℕ) :
    (∫ z : ℂ, ‖z‖^n * Real.exp (-‖z‖^2)) =
      Real.pi * Real.Gamma (((n : ℝ)+2)/2) := by
  have h := Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := (n:ℝ)) (by norm_num) (by linarith [show (0:ℝ) ≤ n by positivity])
  simpa [Real.rpow_natCast,Real.rpow_two] using h

theorem integrable_term (a b : ℕ) : Integrable (term a b) := by
  classical
  have hc : Continuous (term a b) := by
    unfold term density₁
    apply Continuous.mul (by fun_prop)
    exact (continuous_id.pow _).mul (Complex.continuous_conj.comp (continuous_id.pow _))
  apply (integrable_norm_iff hc.aestronglyMeasurable).mp
  have hr : Integrable (fun z : ℂ => ‖z‖^(a+b) * Real.exp (-‖z‖^2)) := by
    apply Classical.byContradiction
    intro h
    have hz := (radial (a+b)).symm.trans (integral_undef h)
    have hp : 0 < Real.pi * Real.Gamma ((((a+b:ℕ):ℝ)+2)/2) :=
      mul_pos Real.pi_pos (Real.Gamma_pos_of_pos (by positivity))
    exact hp.ne' hz
  convert hr.div_const Real.pi using 1
  funext z
  have hn : 0 ≤ density₁ z := by unfold density₁; positivity
  simp only [term,norm_mul,Complex.norm_real,Real.norm_of_nonneg hn,Complex.norm_conj,norm_pow]
  rw [density₁,pow_add]
  ring

private theorem angular_zero (a b : ℕ) (hab : a ≠ b) :
    (∫ θ in Ioo (-Real.pi) Real.pi, Complex.exp ((((a:ℂ)-b)*Complex.I) * θ)) = 0 := by
  have hc : ((a:ℂ)-b)*Complex.I ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hab)) Complex.I_ne_zero
  rw [show (volume.restrict (Ioo (-Real.pi) Real.pi)) = volume.restrict (Ioc (-Real.pi) Real.pi) from
    Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_exp_mul_complex hc]
  have he (x : ℂ) : Complex.exp (((a:ℂ)-b)*Complex.I*x) =
      Complex.exp (x*Complex.I)^a / Complex.exp (x*Complex.I)^b := by
    rw [show ((a:ℂ)-b)*Complex.I*x = a*(x*Complex.I) - b*(x*Complex.I) by ring,
      Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_nat_mul]
  rw [he,he,Complex.ofReal_neg,neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I]
  simp

private theorem polar_angle (a b : ℕ) (x : ℝ) :
    (Complex.exp ((x:ℂ)*Complex.I))^a * conj ((Complex.exp ((x:ℂ)*Complex.I))^b) =
      Complex.exp ((((a:ℂ)-b)*Complex.I)*x) := by
  rw [map_pow,← Complex.exp_conj, map_mul,Complex.conj_ofReal,Complex.conj_I,
    ← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_add]
  congr 1
  ring

theorem moment₁ (a b : ℕ) :
    (∫ z : ℂ, term a b z) = if a=b then (a.factorial : ℂ) else 0 := by
  by_cases hab : a=b
  · subst b
    rw [if_pos rfl]
    have eqn (z : ℂ) : term a a z = ((‖z‖^(2*a)*Real.exp (-‖z‖^2)/Real.pi : ℝ) : ℂ) := by
      rw [term,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow]
      push_cast
      rw [density₁]
      push_cast
      rw [show 2*a=a*2 by omega,pow_mul]
      ring
    simp_rw [eqn]
    rw [integral_complex_ofReal, integral_div, radial]
    push_cast
    rw [show (((2:ℝ)*a+2)/2) = a+1 by ring,Real.Gamma_nat_eq_factorial]
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  · rw [if_neg hab,← Complex.integral_comp_polarCoord_symm,polarCoord_target]
    let f (r : ℝ) : ℂ := r * (Real.exp (-|r|^2)/Real.pi : ℝ) * ((r:ℂ)^a*(r:ℂ)^b)
    let g (θ : ℝ) : ℂ := Complex.exp ((((a:ℂ)-b)*Complex.I)*θ)
    have h (p : ℝ × ℝ) : p.1 • term a b (Complex.polarCoord.symm p) = f p.1 * g p.2 := by
      rw [term, density₁, Complex.norm_polarCoord_symm, Complex.polarCoord_symm_apply]
      have phase : (Real.cos p.2 : ℂ) + Real.sin p.2*Complex.I = Complex.exp ((p.2:ℂ)*Complex.I) := by
        simp [Complex.exp_mul_I]
      rw [phase,mul_pow,mul_pow,map_mul,map_pow,Complex.conj_ofReal,Complex.real_smul]
      change _ = _ * Complex.exp _
      rw [← polar_angle]
      ring
    simp_rw [h]
    rw [Measure.volume_eq_prod, setIntegral_prod_mul, show (∫ x in Ioo (-Real.pi) Real.pi, g x) = 0 from angular_zero a b hab,mul_zero]

variable {d : ℕ}

/-- The density is with respect to ordinary product Lebesgue measure on ℂ^d. -/
def density (z : Fin d → ℂ) : ℝ≥0 :=
  ⟨∏ i, density₁ (z i), Finset.prod_nonneg (fun i _ => by unfold density₁; positivity)⟩

theorem density_formula (z : Fin d → ℂ) :
    (density z : ℝ) = Real.exp (-(∑ i, ‖z i‖^2)) / Real.pi^d := by
  change (∏ i, Real.exp (-‖z i‖^2)/Real.pi) = _
  rw [Finset.prod_div_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]
  simp

theorem density_measurable (d : ℕ) : Measurable (@density d) := by
  apply Measurable.subtype_mk
  unfold density₁
  fun_prop

def gaussian (d : ℕ) : Measure (Fin d → ℂ) := volume.withDensity (fun z => (density z : ℝ≥0∞))

def monomial (a : Fin d →₀ ℕ) (z : Fin d → ℂ) : ℂ := ∏ i, z i ^ a i

private theorem density_monomial (a b : Fin d →₀ ℕ) (z : Fin d → ℂ) :
    density z • (monomial a z * conj (monomial b z)) = ∏ i, term (a i) (b i) (z i) := by
  change ((∏ i, density₁ (z i) : ℝ) : ℂ) * _ = _
  simp only [monomial,term, Complex.ofReal_prod, map_prod, Finset.prod_mul_distrib]

theorem integrable_monomials (a b : Fin d →₀ ℕ) :
    Integrable (fun z => monomial a z * conj (monomial b z)) (gaussian d) := by
  rw [gaussian, integrable_withDensity_iff_integrable_smul (density_measurable d)]
  simp_rw [density_monomial]
  exact Integrable.fintype_prod (fun i => integrable_term (a i) (b i))

theorem moment (a b : Fin d →₀ ℕ) :
    (∫ z, monomial a z * conj (monomial b z) ∂gaussian d) =
      if a=b then (factorialWeight a : ℂ) else 0 := by
  classical
  rw [gaussian, integral_withDensity_eq_integral_smul (density_measurable d)]
  simp_rw [density_monomial]
  rw [integral_fintype_prod_eq_prod (Fin d) (fun i => term (a i) (b i))]
  simp_rw [moment₁]
  by_cases he : a=b
  · subst b
    simp [factorialWeight]
  · rw [if_neg he]
    obtain ⟨i,hi⟩ : ∃ i, a i ≠ b i := by
      by_contra! hall
      exact he (Finsupp.ext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private def cross (a b : Fin d →₀ ℕ) (c : (Fin d →₀ ℕ) → ℂ) (z : Fin d → ℂ) : ℂ :=
  (c a * conj (c b)) * (monomial a z * conj (monomial b z))

private theorem cross_integrable (a b : Fin d →₀ ℕ) (c : (Fin d →₀ ℕ) → ℂ) :
    Integrable (cross a b c) (gaussian d) :=
  (integrable_monomials a b).const_mul _

private theorem square_expansion (S : Finset (Fin d →₀ ℕ)) (c : (Fin d →₀ ℕ) → ℂ)
    (z : Fin d → ℂ) :
    (Complex.normSq (∑ a ∈ S, c a * monomial a z) : ℂ) =
      ∑ a ∈ S, ∑ b ∈ S, cross a b c z := by
  rw [← Complex.mul_conj, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_mul,cross]
  ring

theorem integrable_square (S : Finset (Fin d →₀ ℕ)) (c : (Fin d →₀ ℕ) → ℂ) :
    Integrable (fun z => Complex.normSq (∑ a ∈ S, c a * monomial a z)) (gaussian d) := by
  have hh : Integrable (fun z => (Complex.normSq (∑ a ∈ S, c a * monomial a z) : ℂ)) (gaussian d) := by
    simp_rw [square_expansion]
    exact integrable_finset_sum S fun a _ => integrable_finset_sum S fun b _ => cross_integrable a b c
  exact hh.re

theorem finite_square (S : Finset (Fin d →₀ ℕ)) (c : (Fin d →₀ ℕ) → ℂ) :
    (∫ z, Complex.normSq (∑ a ∈ S, c a * monomial a z) ∂gaussian d) =
      ∑ a ∈ S, factorialWeight a * Complex.normSq (c a) := by
  classical
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [square_expansion]
  rw [integral_finset_sum S (fun a _ => integrable_finset_sum S (fun b _ => cross_integrable a b c))]
  push_cast
  apply Finset.sum_congr rfl
  intro a ha
  rw [integral_finset_sum S (fun b _ => cross_integrable a b c)]
  simp only [cross,integral_const_mul,moment]
  rw [Finset.sum_eq_single_of_mem a ha]
  · simp [Complex.mul_conj,mul_comm]
  · intro b _ hb
    simp [Ne.symm hb]

/-- The manuscript's factorial coefficient sum is the squared polynomial L² norm. -/
theorem fock_integral (p : Poly d) :
    (∫ z, Complex.normSq (MvPolynomial.eval z p) ∂gaussian d) = fockSq p := by
  simpa only [MvPolynomial.eval_eq',monomial,fockSq] using finite_square p.support (fun a => p.coeff a)

theorem integrable_polynomial_square (p : Poly d) :
    Integrable (fun z => Complex.normSq (MvPolynomial.eval z p)) (gaussian d) := by
  simpa only [MvPolynomial.eval_eq',monomial] using integrable_square p.support (fun a => p.coeff a)

/-- The density has total mass exactly one, including for zero complex variables. -/
instance gaussian_probability (d : ℕ) : IsProbabilityMeasure (gaussian d) where
  measure_univ := by
    apply (ENNReal.toReal_eq_one_iff _).mp
    have h := moment (0 : Fin d →₀ ℕ) 0
    simpa [monomial,factorialWeight, Complex.real_smul,measureReal_def] using
      congrArg Complex.re h

/-- The outer exponent is in the auxiliary variables; its coefficients are
polynomials in the original variables. -/
def jointValue (g : Joint d) (z w : Fin d → ℂ) : ℂ :=
  g.eval₂ (MvPolynomial.eval z) w

private theorem joint_slice (g : Joint d) (z : Fin d → ℂ) :
    (∫ w, Complex.normSq (jointValue g z w) ∂gaussian d) =
      ∑ a ∈ g.support, factorialWeight a * Complex.normSq (MvPolynomial.eval z (g.coeff a)) := by
  simpa only [jointValue,MvPolynomial.eval₂_eq',monomial] using
    finite_square g.support (fun a => MvPolynomial.eval z (g.coeff a))

theorem joint_iterated (g : Joint d) :
    (∫ z, ∫ w, Complex.normSq (jointValue g z w) ∂gaussian d ∂gaussian d) = jointSq g := by
  simp_rw [joint_slice]
  have ih (a : Fin d →₀ ℕ) := (integrable_polynomial_square (g.coeff a)).const_mul (factorialWeight a)
  rw [integral_finset_sum _ (fun a _ => ih a)]
  simp_rw [integral_const_mul, fock_integral]
  rfl

theorem joint_integrable (g : Joint d) :
    Integrable (fun zw : (Fin d → ℂ) × (Fin d → ℂ) => Complex.normSq (jointValue g zw.1 zw.2))
      ((gaussian d).prod (gaussian d)) := by
  have hcont : Continuous (fun zw : (Fin d → ℂ) × (Fin d → ℂ) => jointValue g zw.1 zw.2) := by
    simp only [jointValue,MvPolynomial.eval₂_eq']
    apply continuous_finset_sum
    intro a _
    exact ((g.coeff a).continuous_eval.comp continuous_fst).mul (by fun_prop)
  apply (integrable_prod_iff ((Complex.continuous_normSq.comp hcont).aestronglyMeasurable)).mpr
  constructor
  · apply Filter.Eventually.of_forall
    intro z
    simpa only [jointValue,MvPolynomial.eval₂_eq',monomial] using
      integrable_square g.support (fun a => MvPolynomial.eval z (g.coeff a))
  · change Integrable (fun z => ∫ w, ‖Complex.normSq (jointValue g z w)‖ ∂gaussian d) (gaussian d)
    simp_rw [Real.norm_of_nonneg (Complex.normSq_nonneg _), joint_slice]
    exact integrable_finset_sum _ (fun a _ => (integrable_polynomial_square (g.coeff a)).const_mul _)

/-- The actual product Gaussian norm is exactly the nested factorial norm. -/
theorem joint_integral (g : Joint d) :
    (∫ zw : (Fin d → ℂ) × (Fin d → ℂ), Complex.normSq (jointValue g zw.1 zw.2)
      ∂(gaussian d).prod (gaussian d)) = jointSq g := by
  rw [integral_prod _ (joint_integrable g)]
  exact joint_iterated g

theorem shifted_value (p : Poly d) (z w : Fin d → ℂ) :
    jointValue (shifted p) z w = MvPolynomial.eval (z+w) p := by
  let φ := MvPolynomial.eval₂Hom (MvPolynomial.eval z) w
  have he : φ.comp shifted = MvPolynomial.eval (z+w) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [φ, shifted]
    · intro i
      simp [φ, shifted]
  exact DFunLike.congr_fun he p

theorem jet_value {s : ℕ} (p c : Fin s → Poly d) (z w : Fin d → ℂ) :
    jointValue (jet p c) z w = ∑ i, MvPolynomial.eval (z+w) (p i) * MvPolynomial.eval z (c i) := by
  let φ := MvPolynomial.eval₂Hom (MvPolynomial.eval z) w
  change φ (∑ i, shifted (p i) * MvPolynomial.C (c i)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul]
  exact congrArg₂ (· * ·) (shifted_value (p i) z w) (MvPolynomial.eval₂_C _ _ _)

/-- Exact product-measure interpretation of the translated polynomial in the division estimate. -/
theorem jet_integral {s : ℕ} (p c : Fin s → Poly d) :
    (∫ zw : (Fin d → ℂ) × (Fin d → ℂ), Complex.normSq
      (∑ i, MvPolynomial.eval (zw.1+zw.2) (p i) * MvPolynomial.eval zw.1 (c i))
        ∂(gaussian d).prod (gaussian d)) = jointSq (jet p c) := by
  simpa only [jet_value] using joint_integral (jet p c)

end AD470.GaussianMoments
