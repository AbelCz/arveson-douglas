import AD470.CylinderInverse
import AD470.WienerRing
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section
open scoped BigOperators
namespace AD470.PolynomialSymbol
open MvPolynomial CylinderInverse WienerConvolution WienerNeumann WienerRing

private abbrev Exp (k : ℕ) := Fin (k+1) →₀ ℕ

/-- The factor acquired by a monomial on the scaled cylinder. -/
def amplitude {k : ℕ} (R ρ : ℝ) (a : Exp k) : ℂ :=
  (ρ : ℂ)^(∑ i : Fin k, a i.succ) * (R : ℂ)^(a 0)

theorem amplitude_add {k : ℕ} (R ρ : ℝ) (a b : Exp k) :
    amplitude R ρ (a+b) = amplitude R ρ a * amplitude R ρ b := by
  simp only [amplitude,Finsupp.add_apply,Finset.sum_add_distrib,pow_add]
  ring

theorem index_add {k : ℕ} (a b : Exp k) : index (a+b) = index a + index b := by
  apply Prod.ext
  · simp [index]
  · funext i
    change (a+b) i.succ = a i.succ + b i.succ
    rfl

private def monoidImage {k : ℕ} (R ρ : ℝ) :
    Multiplicative (Exp k) →* W (MixedIndex k) where
  toFun a := point (index a.toAdd) (amplitude R ρ a.toAdd)
  map_one' := by
    change point (index (0 : Exp k)) (amplitude R ρ 0) = point 0 1
    have hz : index (0 : Exp k) = 0 := rfl
    rw [hz]
    simp [amplitude]
  map_mul' a b := by
    change point (index (a.toAdd+b.toAdd)) (amplitude R ρ (a.toAdd+b.toAdd)) = _
    rw [point_mul_point, amplitude_add, index_add]

/-- The polynomial ring map to the actual mixed Wiener ring for the two radii. -/
def symbolHom {k : ℕ} (R ρ : ℝ) : Poly k →+* W (MixedIndex k) :=
  AddMonoidAlgebra.liftNCRingHom constantHom (monoidImage R ρ) (fun _ _ => Commute.all ..)

theorem symbolHom_monomial {k : ℕ} (R ρ : ℝ) (a : Exp k) (z : ℂ) :
    symbolHom R ρ (monomial a z) = point (index a) (z * amplitude R ρ a) := by
  change AddMonoidAlgebra.liftNC _ _ (AddMonoidAlgebra.single a z) = _
  rw [AddMonoidAlgebra.liftNC_single]
  change point 0 z * point (index a) (amplitude R ρ a) = _
  rw [point_mul_point,zero_add]

/-- Coefficient identification with the exact array inverted by the cylinder theorem. -/
theorem coeff_symbolHom {k : ℕ} (R ρ : ℝ) (p : Poly k) :
    WienerRing.coeff (symbolHom R ρ p) = scaleTransverse (symbol R p) ρ := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial a z =>
    funext x
    rw [symbolHom_monomial,coeff_point]
    by_cases hx : x = index a
    · subst x
      simp only [if_pos rfl,scaleTransverse,symbol_index,coeff_monomial]
      simp [amplitude,index,Finsupp.tail,Fin.tail]
      ring
    · rw [if_neg hx]
      by_cases hp : 0 ≤ x.1
      · have ha : a ≠ exponent x := by
          intro he
          exact hx ((index_exponent x hp).symm.trans (congrArg index he.symm))
        simp [scaleTransverse,symbol,hp,coeff_monomial,ha,Ne.symm ha]
      · simp [scaleTransverse,symbol,hp]
  | add p q hp hq =>
    funext x
    rw [map_add,WienerRing.coeff_add,hp,hq]
    by_cases hx : 0 ≤ x.1 <;> simp [scaleTransverse,symbol,hx,mul_add]

theorem symbolHom_det {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R ρ : ℝ) (P : Matrix ι ι (Poly k)) :
    symbolHom R ρ P.det = (P.map (symbolHom R ρ)).det :=
  (symbolHom R ρ).map_det P

/-- Scaling by any two radii in [0,1] costs at most the unscaled coefficient sum. -/
theorem symbolHom_norm_le {k : ℕ} (p : Poly k) {R ρ : ℝ} (hr : 0 ≤ R) (hr' : R ≤ 1)
    (ht : 0 ≤ ρ) (ht' : ρ ≤ 1) :
    normOne (WienerRing.coeff (symbolHom R ρ p)) ≤ ∑ a ∈ p.support, ‖p.coeff a‖ := by
  refine le_trans ?_ (symbol_norm_le p hr hr')
  apply (abs_coeff _).tsum_le_tsum _ (symbol_summable R p)
  intro x
  rw [coeff_symbolHom,scaleTransverse,norm_mul,norm_pow,Complex.norm_real, Real.norm_of_nonneg ht]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht ht')

theorem unit_of_cylinder {k : ℕ} (R ρ : ℝ) (p : Poly k) {v : MixedIndex k → ℂ}
    (hv : AbsolutelySummable v) (hi : convolution v (scaleTransverse (symbol R p) ρ) = delta) :
    (show W (MixedIndex k) from pack v hv) * symbolHom R ρ p = 1 := by
  apply WienerRing.ext
  intro x
  rw [WienerRing.coeff_mul,WienerRing.coeff_one,coeff_symbolHom]
  exact congrFun hi x

end AD470.PolynomialSymbol
