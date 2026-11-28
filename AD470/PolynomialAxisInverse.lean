import AD470.LinearWienerInverse
import AD470.WienerLaws

noncomputable section
open scoped Polynomial BigOperators
open Polynomial
namespace AD470
open WienerConvolution

/-- Coefficient array of p(Ru) on the bilateral axis. -/
def axisSymbol (R : ℝ) (p : ℂ[X]) (n : ℤ) : ℂ :=
  if 0 ≤ n then (R : ℂ)^n.toNat * p.coeff n.toNat else 0

private theorem finite_axis (R : ℝ) (p : ℂ[X]) :
    axisSymbol R p = polynomial (m := p.natDegree) (fun k => (R : ℂ)^k.val * p.coeff k.val) := by
  funext n
  by_cases hn : 0 ≤ n
  · by_cases hk : n < ((p.natDegree+1 : ℕ) : ℤ)
    · simp only [axisSymbol, polynomial, if_pos hn, dif_pos (And.intro hn hk)]
    · have ht : p.natDegree < n.toNat := by omega
      simp [axisSymbol, polynomial, hn, hk, Polynomial.coeff_eq_zero_of_natDegree_lt ht]
  · simp [axisSymbol, polynomial, hn]

theorem axisSymbol_summable (R : ℝ) (p : ℂ[X]) : AbsolutelySummable (axisSymbol R p) := by
  rw [finite_axis]
  exact polynomial_summable _

private theorem linearSymbol_mul (R : ℝ) (z : ℂ) (p : ℂ[X]) :
    convolution (linearSymbol R z) (axisSymbol R p) = axisSymbol R ((X-C z)*p) := by
  funext n
  rw [linearSymbol, polynomial_convolution, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.val_zero,
    Fin.val_one, Nat.cast_zero, Nat.cast_one, sub_zero]
  cases n with
  | negSucc n =>
      simp (disch := omega) [axisSymbol, Int.negSucc_eq]
      omega
  | ofNat n =>
    cases n with
    | zero => simp [axisSymbol, sub_mul, coeff_sub]
    | succ n =>
      simp (disch := omega) [axisSymbol, sub_mul, coeff_sub, Polynomial.coeff_X_mul, pow_succ]
      split_ifs <;> first | omega | ring

private theorem axis_one (R : ℝ) : axisSymbol R 1 = delta := by
  funext n
  cases n with
  | ofNat n => cases n <;> simp (disch := omega) [axisSymbol, delta, Polynomial.coeff_one]
               split_ifs <;> first | rfl | exfalso; omega
  | negSucc n => simp [axisSymbol, delta]

private theorem delta_mass : HasSum (fun n : ℤ => ‖delta n‖) 1 := by
  classical
  convert (hasSum_ite_eq (0 : ℤ) (1 : ℝ)) using 1
  ext n
  by_cases h : n = 0 <;> simp [delta,h]

theorem axis_product_inverse (R : ℝ) (hR : 0 < R) (roots : Multiset ℂ)
    (h : ∀ z ∈ roots, R ≠ ‖z‖) :
    ∃ a : Coefficients ℤ, normOne a.coeff ≤ inverseFactorMass R roots ∧
      convolution (axisSymbol R (roots.map (fun z => X-C z)).prod) a.coeff = delta := by
  induction roots using Multiset.induction_on with
  | empty =>
    refine ⟨⟨delta, delta_mass.summable⟩, ?_, ?_⟩
    · simp [normOne, inverseFactorMass, delta_mass.tsum_eq]
    · simp [axis_one, convolution_delta_left]
  | cons z s ih =>
    obtain ⟨b,hb,hinvb⟩ := ih (fun w hw => h w (Multiset.mem_cons_of_mem hw))
    obtain ⟨a,ha,hinva⟩ := linear_axis_inverse R z hR (h z (by simp))
    have hinva' : convolution (linearSymbol R z) a.coeff = delta := by
      funext n
      by_cases he : n = 0 <;> simpa [delta,he] using hinva n
    let q : ℂ[X] := (s.map (fun w => X-C w)).prod
    refine ⟨multiply b a, ?_, ?_⟩
    · simp only [inverseFactorMass, Multiset.map_cons, Multiset.prod_cons]
      rw [mul_comm]
      exact (multiply_norm_le b a).trans (by rw [ha]; exact mul_le_mul_of_nonneg_right hb (by positivity))
    · simp only [Multiset.map_cons, Multiset.prod_cons]
      change convolution (axisSymbol R ((X-C z)*q)) (convolution b.coeff a.coeff) = delta
      have fl : AbsolutelySummable (linearSymbol R z) := polynomial_summable _
      change convolution (axisSymbol R q) b.coeff = delta at hinvb
      rw [← linearSymbol_mul, convolution_assoc fl (axisSymbol_summable R q)
        (convolution_summable_and_bound b.summable_norm a.summable_norm).1,
        ← convolution_assoc (axisSymbol_summable R q) b.summable_norm a.summable_norm,
        hinvb, convolution_delta_left]
      exact hinva'

private theorem scaled_inverse (c : ℂ) (hc : c ≠ 0) (f : ℤ → ℂ)
    (a : Coefficients ℤ) (ha : convolution f a.coeff = delta) :
    ∃ b : Coefficients ℤ, normOne b.coeff = ‖c‖⁻¹ * normOne a.coeff ∧
      convolution (fun n => c * f n) b.coeff = delta := by
  let b := fun n => c⁻¹ * a.coeff n
  have habs : ∀ n, ‖b n‖ = ‖c‖⁻¹ * ‖a.coeff n‖ := by simp [b,norm_mul]
  have hsum : HasSum (fun n => ‖b n‖) (‖c‖⁻¹ * normOne a.coeff) := by
    simpa only [habs] using a.summable_norm.hasSum.mul_left ‖c‖⁻¹
  refine ⟨⟨b,hsum.summable⟩, hsum.tsum_eq, ?_⟩
  rw [← ha]
  funext n
  apply tsum_congr
  intro t
  change (c * f t.val.1) * (c⁻¹ * a.coeff t.val.2) = _
  field_simp [hc]
  ring

/-- Actual inverse of the entire polynomial symbol p(Ru) and the
degree/complexity-only bound required at the base of transverse perturbation. -/
theorem uniform_axis_inverse (p : ℂ[X]) (g : ℕ) (hg : p.natDegree ≤ g)
    (t β : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/8) (hb : 0 < β) (he : β ≤ ‖p.eval (t : ℂ)‖) :
    ∃ l < g+1, ∃ a : Coefficients ℤ,
      convolution (axisSymbol (radius g l) p) a.coeff = delta ∧
      normOne a.coeff ≤ β⁻¹ * (1+(gap g)⁻¹)^g := by
  have hp : p ≠ 0 := by intro hp; subst p; simp at he; linarith
  have hc := Polynomial.leadingCoeff_ne_zero.mpr hp
  obtain ⟨l, hl, hs, hprod⟩ := exists_axis_product_bound p g hg t β ht ht' hb he
  let R := radius g l
  have hR : 0 < R := by dsimp [R]; linarith [(radius_range hl).1]
  have hsep (z : ℂ) (hz : z ∈ p.roots) : R ≠ ‖z‖ := by
    have h := hs z ((Polynomial.mem_roots hp).mp hz)
    change gap g ≤ |R - ‖z‖| at h
    intro heq
    rw [heq, sub_self, abs_zero] at h
    exact (not_le.mpr (gap_pos g)) h
  obtain ⟨a, ha, hv⟩ := axis_product_inverse R hR p.roots hsep
  obtain ⟨b, hb', hv'⟩ := scaled_inverse p.leadingCoeff hc _ a hv
  refine ⟨l, hl, b, ?_, ?_⟩
  · have hfac := Polynomial.eq_prod_roots_of_splits_id (IsAlgClosed.splits p)
    have hsymbol : axisSymbol R p = fun n => p.leadingCoeff *
        axisSymbol R (p.roots.map (fun z => X-C z)).prod n := by
      funext n
      have hcoeff := congrArg (fun u : ℂ[X] => u.coeff n.toNat) hfac
      by_cases hn : 0 ≤ n
      · simp only [axisSymbol, if_pos hn]
        simp only [Polynomial.coeff_C_mul] at hcoeff
        rw [show p.coeff n.toNat = _ from hcoeff]
        ring
      · simp [axisSymbol, hn]
    change convolution (axisSymbol R p) b.coeff = delta
    rwa [hsymbol]
  · rw [hb']
    exact (mul_le_mul_of_nonneg_left ha (inv_nonneg.mpr (norm_nonneg _))).trans hprod

#print axioms uniform_axis_inverse
end AD470
