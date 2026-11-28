import AD470.FrozenIsometry
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The holomorphic Gaussian twist on shifted balls and both directions
of the passage between frozen and moving weighted supremum estimates. -/
noncomputable section
open scoped BigOperators
namespace AD470.GaussianTwist

open FrozenTransport FixedComplex
variable {k : ℕ}
abbrev E (k : ℕ) := EuclideanSpace ℂ (Fin k)

def half (z : E k) : ℝ := Real.exp (-‖z‖^2 / 2)
def twist (a z : E k) : ℂ := Complex.exp (-(innerSL ℂ a z) + ((‖a‖^2/2 : ℝ) : ℂ))

theorem twist_ne (a z : E k) : twist a z ≠ 0 := Complex.exp_ne_zero _

theorem twist_holomorphic (a : E k) : Differentiable ℂ (twist a) :=
  Complex.differentiable_exp.comp (((innerSL ℂ a).differentiable.neg).add (differentiable_const _))

theorem inverse_holomorphic (a : E k) : Differentiable ℂ (fun z => (twist a z)⁻¹) :=
  (twist_holomorphic a).inv (twist_ne a)

theorem half_identity (a z : E k) : ‖twist a z‖ * half (z-a) = half z := by
  simp only [twist,half,Complex.norm_exp,Complex.add_re,Complex.neg_re,Complex.ofReal_re,
    ← Real.exp_add]
  congr 1
  rw [norm_sub_rev z a, norm_sub_sq (𝕜 := ℂ) a z,innerSL_apply]
  change -(innerSL ℂ a z).re + ‖a‖^2/2 + -(‖a‖^2 - 2*(innerSL ℂ a z).re + ‖z‖^2)/2 = -‖z‖^2/2
  ring

def fiber (I : Ideal (Poly k)) (L n : ℕ) (a : E k) (v : Fin (sequence I L n).source → ℂ) : ℝ :=
  Real.sqrt (movingSq I L (fun i => a i) n v)

theorem fiber_smul (I : Ideal (Poly k)) (L n : ℕ) (a : E k) (c : ℂ)
    (v : Fin (sequence I L n).source → ℂ) : fiber I L n a (c • v) = ‖c‖ * fiber I L n a v := by
  simp only [fiber,← FrozenIsometry.change_norm,map_smul,norm_smul]

def factor (I : Ideal (Poly k)) (L n : ℕ) (ρ : ℝ) : ℝ :=
  growthConstant I L n * (1+ρ)^growthDegree I L n

theorem factor_nonneg (I : Ideal (Poly k)) (L n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ factor I L n ρ :=
  mul_nonneg (growthConstant_nonneg ..) (pow_nonneg (by linarith) _)

theorem within_radius (I : Ideal (Poly k)) (L n : ℕ) (z a : E k) {ρ : ℝ} (h : ‖z-a‖ ≤ ρ)
    (v : Fin (sequence I L n).source → ℂ) :
    fiber I L n z v ≤ factor I L n ρ * fiber I L n a v ∧
    fiber I L n a v ≤ factor I L n ρ * fiber I L n z v := by
  have ht := compare_norm I L n z a v
  have hm : factor I L n ‖z-a‖ ≤ factor I L n ρ :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (growthConstant_nonneg ..)
  exact ⟨ht.1.trans (mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg _)),
    ht.2.trans (mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg _))⟩

/-- Input estimate for feeding the holomorphically twisted section to a
local solver in coordinates frozen at a. -/
theorem freeze_input (I : Ideal (Poly k)) (L n : ℕ) (a z : E k) {ρ M : ℝ}
    (h : ‖z-a‖ ≤ ρ) (v : Fin (sequence I L n).source → ℂ)
    (hv : fiber I L n z v * half z ≤ M) :
    fiber I L n a (twist a z • v) ≤ factor I L n ρ * (Real.exp (ρ^2/2)*M) := by
  have hρ := (norm_nonneg _).trans h
  have hpos : 0 < half (z-a) := Real.exp_pos _
  have htw : ‖twist a z‖ * (fiber I L n z v) ≤ Real.exp (ρ^2/2)*M := by
    have hm : (‖twist a z‖ * fiber I L n z v) * half (z-a) ≤ M := by
      rw [mul_right_comm,half_identity,mul_comm]
      exact hv
    have hM : 0 ≤ M := (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le).trans hv
    have hi := (le_div_iff₀ hpos).mpr hm
    have he : (half (z-a))⁻¹ = Real.exp (‖z-a‖^2/2) := by rw [half,← Real.exp_neg]; congr 1; ring
    rw [div_eq_mul_inv,he] at hi
    have he' : Real.exp (‖z-a‖^2/2) ≤ Real.exp (ρ^2/2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (ρ-‖z-a‖),mul_nonneg (sub_nonneg.mpr h) (norm_nonneg (z-a))]
    exact (hi.trans (mul_le_mul_of_nonneg_left he' hM)).trans_eq (mul_comm ..)
  rw [fiber_smul]
  calc
    _ ≤ ‖twist a z‖ * (factor I L n ρ * fiber I L n z v) :=
      mul_le_mul_of_nonneg_left (within_radius I L n z a h v).2 (norm_nonneg _)
    _ = factor I L n ρ * (‖twist a z‖ * fiber I L n z v) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left htw (factor_nonneg I L n hρ)

/-- A frozen bound on a returned lift passes to the moving Gaussian norm
after undoing the same twist. -/
theorem unfreeze_output (I : Ideal (Poly k)) (L n : ℕ) (a z : E k) {ρ B : ℝ}
    (h : ‖z-a‖ ≤ ρ) (v : Fin (sequence I L n).source → ℂ) (hv : fiber I L n a v ≤ B) :
    fiber I L n z ((twist a z)⁻¹ • v) * half z ≤ factor I L n ρ * B := by
  have hz : ‖twist a z‖ ≠ 0 := norm_ne_zero_iff.mpr (twist_ne a z)
  have hb : half (z-a) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖z-a‖])
  rw [fiber_smul,norm_inv,← half_identity a z]
  calc
    _ = fiber I L n z v * half (z-a) := by field_simp; ring
    _ ≤ fiber I L n z v := mul_le_of_le_one_right (Real.sqrt_nonneg _) hb
    _ ≤ _ := (within_radius I L n z a h v).1.trans
      (mul_le_mul_of_nonneg_left hv (factor_nonneg I L n ((norm_nonneg _).trans h)))

end AD470.GaussianTwist
