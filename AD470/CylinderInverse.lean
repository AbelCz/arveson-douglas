import AD470.PolynomialAxisInverse
import AD470.WienerPerturbation
import Mathlib.Algebra.MvPolynomial.Equiv

noncomputable section
open scoped BigOperators Polynomial
namespace AD470.CylinderInverse
open MvPolynomial WienerConvolution WienerNeumann

abbrev Poly (k : ℕ) := MvPolynomial (Fin (k+1)) ℂ

def index {k : ℕ} (a : Fin (k+1) →₀ ℕ) : MixedIndex k :=
  ((a 0 : ℤ), a.tail)

def exponent {k : ℕ} (x : MixedIndex k) : Fin (k+1) →₀ ℕ :=
  Finsupp.cons x.1.toNat (Finsupp.equivFunOnFinite.symm x.2)

@[simp] theorem exponent_index {k : ℕ} (a : Fin (k+1) →₀ ℕ) : exponent (index a) = a := by
  simpa only [exponent, index, Int.toNat_natCast, Finsupp.equivFunOnFinite_symm_coe] using
    Finsupp.cons_tail a

theorem index_exponent {k : ℕ} (x : MixedIndex k) (hx : 0 ≤ x.1) : index (exponent x) = x := by
  apply Prod.ext
  · change ((exponent x) 0 : ℤ) = _
    simp [exponent, Int.toNat_of_nonneg hx]
  · simp [index,exponent]

def symbol {k : ℕ} (R : ℝ) (p : Poly k) (x : MixedIndex k) : ℂ :=
  if 0 ≤ x.1 then (R : ℂ)^x.1.toNat * p.coeff (exponent x) else 0

@[simp] theorem symbol_index {k : ℕ} (R : ℝ) (p : Poly k) (a : Fin (k+1) →₀ ℕ) :
    symbol R p (index a) = (R : ℂ)^(a 0) * p.coeff a := by
  have h : 0 ≤ (index a).1 := Int.natCast_nonneg _
  rw [symbol, if_pos h, exponent_index]
  rfl

private theorem off_support {k : ℕ} (R : ℝ) (p : Poly k) (x : MixedIndex k)
    (hx : x ∉ p.support.image index) : symbol R p x = 0 := by
  classical
  by_cases h : 0 ≤ x.1
  · have h' : exponent x ∉ p.support := fun ht =>
      hx (Finset.mem_image.mpr ⟨_,ht,index_exponent x h⟩)
    simp [symbol,h,not_mem_support_iff.mp h']
  · simp [symbol,h]

theorem symbol_summable {k : ℕ} (R : ℝ) (p : Poly k) : AbsolutelySummable (symbol R p) := by
  classical
  apply summable_of_finite_support
  apply (p.support.image index).finite_toSet.subset
  intro x hx
  by_contra h
  exact hx (by simp [off_support R p x h])

theorem symbol_norm {k : ℕ} (R : ℝ) (p : Poly k) :
    normOne (symbol R p) = ∑ a ∈ p.support, ‖(R : ℂ)^(a 0) * p.coeff a‖ := by
  classical
  unfold normOne
  rw [tsum_eq_sum (s := p.support.image index) (fun x hx => by simp [off_support R p x hx])]
  rw [Finset.sum_image]
  · simp only [symbol_index]
  · intro a _ b _ h
    simpa only [exponent_index] using congrArg exponent h

theorem symbol_norm_le {k : ℕ} (p : Poly k) {R : ℝ} (hr : 0 ≤ R) (hr' : R ≤ 1) :
    normOne (symbol R p) ≤ ∑ a ∈ p.support, ‖p.coeff a‖ := by
  rw [symbol_norm]
  apply Finset.sum_le_sum
  intro a _
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr hr')

def onAxis {k : ℕ} (p : Poly k) : ℂ[X] :=
  ((finSuccEquiv ℂ k) p).map constantCoeff

theorem eval_onAxis {k : ℕ} (p : Poly k) (t : ℂ) :
    (onAxis p).eval t = MvPolynomial.eval (Fin.cons t (0 : Fin k → ℂ)) p := by
  simpa only [onAxis, eval_zero] using (eval_eq_eval_mv_eval' (0 : Fin k → ℂ) t p).symm

theorem axis_slice {k : ℕ} (p : Poly k) (R : ℝ) :
    (fun n => symbol R p (n,0)) = axisSymbol R (onAxis p) := by
  funext n
  simp only [symbol,axisSymbol,onAxis,Polynomial.coeff_map,constantCoeff_eq,
    finSuccEquiv_coeff_coeff]
  by_cases h : 0 ≤ n
  · have hz : Finsupp.equivFunOnFinite.symm (0 : Fin k → ℕ) = 0 := by ext; rfl
    simp [exponent,h,hz]
  · simp [h]

theorem degree_onAxis {k : ℕ} (p : Poly k) : (onAxis p).natDegree ≤ p.totalDegree :=
  (Polynomial.natDegree_map_le ..).trans
    (by rw [natDegree_finSuccEquiv]; exact degreeOf_le_totalDegree _ _)

/-- For given bounds on degree, coefficient sum and axis sample, the
transverse radius and inverse norm are uniform over the entire polynomial family. -/
theorem uniform_polynomial_cylinder (k g : ℕ) (β K : ℝ) (hb : 0 < β) (hK : 0 ≤ K) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/2 ∧ ∀ p : Poly k, p.totalDegree ≤ g →
      (∑ a ∈ p.support, ‖p.coeff a‖) ≤ K →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1/8 → β ≤ ‖MvPolynomial.eval (Fin.cons (t : ℂ) 0) p‖ →
      ∃ l < g+1, ∃ v : MixedIndex k → ℂ, AbsolutelySummable v ∧
        convolution (scaleTransverse (symbol (radius g l) p) ρ) v = delta ∧
        convolution v (scaleTransverse (symbol (radius g l) p) ρ) = delta ∧
        normOne v ≤ 2 * (β⁻¹ * (1+(gap g)⁻¹)^g) := by
  let M := β⁻¹ * (1+(gap g)⁻¹)^g
  have hgap := gap_pos g
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let ρ := 1/(2*(1+M*K))
  have hden : 1 ≤ 2*(1+M*K) := by linarith [mul_nonneg hM hK]
  have hrho : 0 < ρ := one_div_pos.mpr (by linarith)
  have hrho' : ρ ≤ 1 := by dsimp [ρ]; exact (div_le_one (by linarith)).mpr hden
  have hhalf : ρ ≤ 1/2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [mul_nonneg hM hK]
  refine ⟨ρ,hrho,hhalf,?_⟩
  intro p hp hpK t ht ht' he
  rw [← eval_onAxis] at he
  obtain ⟨l,hl,a,hi,ha⟩ := uniform_axis_inverse (onAxis p) g ((degree_onAxis p).trans hp)
    t β ht ht' hb he
  let B := symbol (radius g l) p
  have hnorm : normOne B ≤ K :=
    (symbol_norm_le p (by linarith [(radius_range hl).1]) (by linarith [(radius_range hl).2])).trans hpK
  have hi' : convolution (fun n => B (n,0)) a.coeff = delta := by
    rw [show (fun n => B (n,0)) = _ from axis_slice p (radius g l)]
    exact hi
  have h0 : 0 ≤ normOne B := tsum_nonneg fun _ => norm_nonneg _
  have h1 : 0 ≤ normOne a.coeff := tsum_nonneg fun _ => norm_nonneg _
  have hprod : normOne a.coeff * normOne B ≤ M*K := mul_le_mul ha hnorm h0 hM
  have hrad : ρ ≤ 1/(2*(1+normOne a.coeff*normOne B)) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  obtain ⟨_,v,hv,hinv,hvin,hs⟩ := WienerPerturbation.inverse_from_axis
    (symbol_summable _ _) a.summable_norm hi' hrho.le hrho' hrad
  exact ⟨l,hl,v,hv,hinv,hvin,hs.trans (mul_le_mul_of_nonneg_left ha (by norm_num))⟩

#print axioms uniform_polynomial_cylinder
end AD470.CylinderInverse
