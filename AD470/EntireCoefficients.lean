import AD470.BallInput
import Mathlib.Algebra.Order.Antidiag.Finsupp

/-! All-radius Cauchy coefficients of an entire function, without a Gaussian
    integrability hypothesis on that function. -/

noncomputable section
open Complex MeasureTheory
open scoped BigOperators
namespace AD470.EntireCoefficients
open BallTaylor LocalKernel WienerRing ChartSubstitution BallFrame

private theorem contour_bounded {d : ℕ} {R : ℝ} (hR : 0 < R) (f : Coord d → ℂ)
    (hf : Continuous f) : ∃ M : ℝ, ∀ θ, ‖f (torusMap 0 (fun _ => R) θ)‖ ≤ M := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Coord d) R).bddAbove_image hf.norm.continuousOn
  refine ⟨M, fun θ => hM ?_⟩
  apply Set.mem_image_of_mem
  rw [mem_closedBall_zero_iff]
  exact (pi_norm_le_iff_of_nonneg hR.le).mpr (fun i => (torus_norm hR.le θ i).le)

private theorem scaled_summable {d : ℕ} {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (hle : r ≤ R/2)
    (f : Coord d → ℂ) (hf : Continuous f) :
    Summable (fun a : Multi d => ‖cauchyCoeff R f a‖ * r^(∑ i, a i)) := by
  obtain ⟨M,hM⟩ := contour_bounded hR f hf
  exact Summable.of_nonneg_of_le (fun _ => by positivity) (fun a =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hle _) (norm_nonneg _))
    (weighted_coeff_sum hR f hM).1

private def sample {d : ℕ} {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (hle : r ≤ R/2)
    (f : Coord d → ℂ) (hf : Continuous f) : Taylor d :=
  WienerNeumann.pack (fun a => (r:ℂ)^(∑ i, a i) * cauchyCoeff R f a) (by
    unfold WienerConvolution.AbsolutelySummable
    simpa only [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr,mul_comm (r^_) _]
      using scaled_summable hR hr hle f hf)

private theorem sample_value {d : ℕ} {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (hle : r ≤ R/2)
    (f : Coord d → ℂ) (hf : Differentiable ℂ f) (x : Coord d) (hx : ∀ i, ‖x i‖ ≤ 1) :
    value x (sample hR hr hle f hf.continuous) = f ((r:ℂ) • x) := by
  obtain ⟨M,hM⟩ := contour_bounded hR f hf.continuous
  have hz (i : Fin d) : ‖((r:ℂ) • x) i‖ ≤ R/2 := by
    simp [norm_smul,Complex.norm_real,Real.norm_of_nonneg hr]
    exact (mul_le_of_le_one_right hr (hx i)).trans hle
  rw [← (cauchyCoeff_hasSum hR _ hz f hf.differentiableOn hM).tsum_eq]
  apply tsum_congr
  intro a
  change ((r:ℂ)^(∑ i, a i) * _) * (∏ i, x i^a i) = _ * ∏ i, (((r:ℂ)*x i)^a i)
  simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  ring

theorem contour_independent {d : ℕ} {R S : ℝ} (hR : 0 < R) (hS : 0 < S) (f : Coord d → ℂ)
    (hf : Differentiable ℂ f) (a : Multi d) : cauchyCoeff R f a = cauchyCoeff S f a := by
  let r := min (R/2) (S/2)
  have hp : 0 < r := lt_min (by positivity) (by positivity)
  have h1 : r ≤ R/2 := min_le_left _ _
  have h2 : r ≤ S/2 := min_le_right _ _
  let A := sample hR hp.le h1 f hf.continuous
  let B := sample hS hp.le h2 f hf.continuous
  have eqn : A-B = 0 := by
    apply BallInput.value_unique
    intro x hx
    rw [← valueHom_apply x hx, map_sub, valueHom_apply, valueHom_apply,
      sample_value hR hp.le h1 f hf x hx, sample_value hS hp.le h2 f hf x hx, sub_self]
  have same := congrArg (fun u : Taylor d => coeff u a) (sub_eq_zero.mp eqn)
  change (r:ℂ)^_ * cauchyCoeff R f a = (r:ℂ)^_ * cauchyCoeff S f a at same
  exact mul_left_cancel₀ (pow_ne_zero _ (by exact_mod_cast hp.ne')) same

def coefficient {d : ℕ} (f : Coord d → ℂ) := cauchyCoeff 1 f

theorem summable_on_radius {d : ℕ} (f : Coord d → ℂ) (hf : Differentiable ℂ f) {r : ℝ} (hr : 0 < r) :
    Summable (fun a : Multi d => ‖coefficient f a‖ * r^(∑ i, a i)) := by
  have hR : 0 < 2*r := by positivity
  have ht := scaled_summable hR hr.le (show r ≤ 2*r/2 by linarith) f hf.continuous
  simpa only [coefficient, contour_independent hR zero_lt_one f hf] using ht

theorem expansion {d : ℕ} (f : Coord d → ℂ) (hf : Differentiable ℂ f) (x : Coord d) :
    HasSum (fun a : Multi d => coefficient f a * ∏ i, x i^a i) (f x) := by
  let r := ‖x‖+1
  have hr : 0 < r := by dsimp [r]; positivity
  have hR : 0 < 2*r := by positivity
  obtain ⟨M,hM⟩ := contour_bounded hR f hf.continuous
  have hx (i : Fin d) : ‖x i‖ ≤ 2*r/2 := by
    have h := norm_le_pi_norm x i
    dsimp [r]
    linarith
  simpa only [coefficient, contour_independent hR zero_lt_one f hf] using
    cauchyCoeff_hasSum hR x hx f hf.differentiableOn hM

def block {d : ℕ} (f : Coord d → ℂ) (n : ℕ) : MvPolynomial (Fin d) ℂ :=
  ∑ a ∈ Finset.finsuppAntidiag Finset.univ n, MvPolynomial.monomial a (coefficient f a)

theorem block_homogeneous {d : ℕ} (f : Coord d → ℂ) (n : ℕ) : (block f n).IsHomogeneous n := by
  apply MvPolynomial.IsHomogeneous.sum
  intro a ha
  have h : ∑ i, a i = n := (Finset.mem_finsuppAntidiag.mp ha).1
  apply MvPolynomial.isHomogeneous_monomial
  rw [← h]
  exact Finsupp.sum_fintype a (fun _ n => n) (fun _ => rfl)

end AD470.EntireCoefficients
