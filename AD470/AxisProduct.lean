import AD470.RootGap
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset

noncomputable section
namespace AD470

def inverseFactorMass (R : ℝ) (roots : Multiset ℂ) : ℝ :=
  (roots.map (fun z => |R - ‖z‖|⁻¹)).prod

theorem inverseFactorMass_nonneg (R : ℝ) (roots : Multiset ℂ) :
    0 ≤ inverseFactorMass R roots := by
  apply Multiset.prod_nonneg
  intro a ha
  obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp ha
  positivity

theorem linear_factors_bound (t R δ : ℝ) (ht : 0 ≤ t) (hs : t+R ≤ 1)
    (hd : 0 < δ) (roots : Multiset ℂ) (sep : ∀ z ∈ roots, δ ≤ |R - ‖z‖|) :
    ‖(roots.map (fun z => (t : ℂ) - z)).prod‖ * inverseFactorMass R roots ≤
      (1 + δ⁻¹)^roots.card := by
  induction roots using Multiset.induction_on with
  | empty => simp [inverseFactorMass]
  | cons z s ih =>
    have hz : δ ≤ |R - ‖z‖| := sep _ (by simp)
    have hfactor : ‖(t : ℂ)-z‖ * |R - ‖z‖|⁻¹ ≤ 1+δ⁻¹ := by
      rw [← div_eq_mul_inv]
      exact (div_le_iff₀ (hd.trans_le hz)).mpr (linear_factor_ratio z t R δ ht hs hd hz)
    have hrest := ih (fun a ha => sep a (Multiset.mem_cons_of_mem ha))
    have hprod := mul_le_mul hfactor hrest
      (mul_nonneg (norm_nonneg _) (inverseFactorMass_nonneg R s)) (by positivity)
    simpa only [inverseFactorMass, Multiset.map_cons, Multiset.prod_cons, norm_mul,
      Multiset.card_cons, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hprod

/-- Uniform reciprocal-product bound on a single axis. The positive lower
bound is on the sampled determinant, not on its leading coefficient. -/
theorem exists_axis_product_bound (p : Polynomial ℂ) (g : ℕ) (hg : p.natDegree ≤ g)
    (t β : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/8) (hb : 0 < β) (he : β ≤ ‖p.eval (t : ℂ)‖) :
    ∃ l < g+1, (∀ z, p.IsRoot z → gap g ≤ |radius g l - ‖z‖|) ∧
      ‖p.leadingCoeff‖⁻¹ * inverseFactorMass (radius g l) p.roots ≤
        β⁻¹ * (1+(gap g)⁻¹)^g := by
  have hp : p ≠ 0 := by
    intro h
    subst p
    simp at he
    linarith
  obtain ⟨l, hl, hsep⟩ := exists_radius_away_from_roots p hp g hg
  refine ⟨l, hl, hsep, ?_⟩
  have hR := (radius_range hl).2
  set R := radius g l
  have hrts := linear_factors_bound t R (gap g) ht (by dsimp [R]; linarith)
    (gap_pos g) p.roots (fun z hz => hsep z ((Polynomial.mem_roots hp).mp hz))
  have hlc : 0 < ‖p.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)
  have heval := Polynomial.eval_eq_prod_roots_sub_of_splits_id (IsAlgClosed.splits p) (t : ℂ)
  rw [heval, norm_mul] at he
  have hcoef : β * ‖p.leadingCoeff‖⁻¹ ≤
      ‖(p.roots.map fun z => (t : ℂ) - z).prod‖ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hlc, mul_comm]
    exact he
  have h := (mul_le_mul_of_nonneg_right hcoef (inverseFactorMass_nonneg R p.roots)).trans hrts
  have hexp : (1+(gap g)⁻¹)^p.roots.card ≤ (1+(gap g)⁻¹)^g := by
    apply pow_le_pow_right₀ _ ((Polynomial.card_roots' p).trans hg)
    linarith [inv_pos.mpr (gap_pos g)]
  rw [← div_eq_inv_mul ((1+(gap g)⁻¹)^g) β, le_div_iff₀ hb]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h.trans hexp

#print axioms exists_axis_product_bound
end AD470
