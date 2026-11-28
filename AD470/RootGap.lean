import AD470.RadiusChoice
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace AD470

def gap (g : ℕ) : ℝ := (18 * (g + 2 : ℝ))⁻¹
def radius (g l : ℕ) : ℝ := 1/3 + 3 * (l + 1 : ℝ) * gap g

theorem gap_pos (g : ℕ) : 0 < gap g := by unfold gap; positivity

private theorem radius_unique_near {g i j : ℕ} (x : ℝ)
    (hi : |radius g i - x| < gap g) (hj : |radius g j - x| < gap g) : i = j := by
  have sep {a b : ℕ} (h : a < b) : 3 * gap g ≤ radius g b - radius g a := by
    have hn : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
    dsimp [radius]
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (gap_pos g).le]
  rcases lt_trichotomy i j with h | h | h
  · have := sep h
    rcases abs_lt.mp hi with ⟨_, _⟩
    rcases abs_lt.mp hj with ⟨_, _⟩
    linarith [gap_pos g]
  · exact h
  · have := sep h
    rcases abs_lt.mp hi with ⟨_, _⟩
    rcases abs_lt.mp hj with ⟨_, _⟩
    linarith [gap_pos g]

/-- One of the fixed circles avoids the moduli of every complex root,
including for multiple roots and a vanishing high-order leading coefficient. -/
theorem exists_radius_away_from_roots (p : Polynomial ℂ) (hp : p ≠ 0)
    (g : ℕ) (hg : p.natDegree ≤ g) :
    ∃ l < g + 1, ∀ z, p.IsRoot z → gap g ≤ |radius g l - ‖z‖| := by
  classical
  let roots := p.roots.toList
  have hcount : roots.length < (List.range (g+1)).length := by
    simp only [roots, Multiset.length_toList, List.length_range]
    exact Nat.lt_succ_of_le ((Polynomial.card_roots' p).trans hg)
  obtain ⟨l, hl, hall⟩ := exists_unobstructed
    (fun (z : ℂ) (l : ℕ) => |radius g l - ‖z‖| < gap g) roots
    (List.range (g+1)) List.nodup_range hcount
    (fun z _ _ _ _ _ hi hj => radius_unique_near ‖z‖ hi hj)
  refine ⟨l, List.mem_range.mp hl, fun z hz => le_of_not_gt ?_⟩
  exact hall z (by simpa [roots] using (Polynomial.mem_roots hp).mpr hz)

/-- Coefficients on all integer powers of the inverse for a root inside. -/
def insideCoeff (R z : ℂ) (n : ℤ) : ℂ :=
  if n < 0 then (z/R)^(-n-1).toNat / R else 0

/-- Multiplication by Ru-z gives the bilateral convolution identity. -/
theorem inside_recurrence (R z : ℂ) (hr : R ≠ 0) (n : ℤ) :
    R * insideCoeff R z (n-1) - z * insideCoeff R z n = if n = 0 then 1 else 0 := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hm : n - 1 < 0 := by omega
    have hpow : (-(n-1)-1).toNat = (-n-1).toNat + 1 := by omega
    simp only [insideCoeff, if_pos hn, if_pos hm, if_neg hn.ne, hpow, pow_succ]
    field_simp
    ring
  · simp [insideCoeff, hr]
  · have hm : ¬ n - 1 < 0 := by omega
    simp [insideCoeff, hm, hn.not_lt, hn.ne']

def outsideCoeff (R z : ℂ) (n : ℤ) : ℂ :=
  if 0 ≤ n then -((R/z)^n.toNat / z) else 0

theorem outside_recurrence (R z : ℂ) (hz : z ≠ 0) (n : ℤ) :
    R * outsideCoeff R z (n-1) - z * outsideCoeff R z n = if n = 0 then 1 else 0 := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hm : ¬ 0 ≤ n - 1 := by omega
    simp only [outsideCoeff, if_neg hm, if_neg (not_le.mpr hn), if_neg hn.ne, mul_zero, sub_zero]
  · simp [outsideCoeff, hz]
  · have hm : 0 ≤ n - 1 := by omega
    have hpow : n.toNat = (n-1).toNat + 1 := by omega
    simp only [outsideCoeff, if_pos hm, if_pos hn.le, if_neg hn.ne', hpow, pow_succ]
    field_simp
    ring

/-- Absolute coefficient mass for the negative geometric expansion of
(Ru-z)⁻¹ when the root is inside the circle. -/
theorem inside_mass (R : ℝ) (z : ℂ) (h : ‖z‖ < R) :
    HasSum (fun n : ℕ => ‖(z / (R : ℂ))^n / (R : ℂ)‖) (R - ‖z‖)⁻¹ := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg _) h
  have hg := (hasSum_geometric_of_lt_one (div_nonneg (norm_nonneg z) hR.le)
    ((div_lt_one hR).mpr h)).mul_right R⁻¹
  convert hg using 1
  · ext n
    simp [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, div_eq_mul_inv]
  · field_simp [hR.ne', (sub_ne_zero.mpr h.ne')]

/-- Absolute coefficient mass for the nonnegative geometric expansion of
(Ru-z)⁻¹ when the root is outside the circle. -/
theorem outside_mass (R : ℝ) (z : ℂ) (hR : 0 < R) (h : R < ‖z‖) :
    HasSum (fun n : ℕ => ‖-(((R : ℂ) / z)^n / z)‖) (‖z‖ - R)⁻¹ := by
  have hz : 0 < ‖z‖ := hR.trans h
  have hg := (hasSum_geometric_of_lt_one (div_nonneg hR.le hz.le)
    ((div_lt_one hz).mpr h)).mul_right ‖z‖⁻¹
  convert hg using 1
  · ext n
    simp [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, div_eq_mul_inv]
  · field_simp [hz.ne', (sub_ne_zero.mpr h.ne')]

theorem radius_range {g l : ℕ} (hl : l < g+1) :
    (1/3 : ℝ) < radius g l ∧ radius g l < 1/2 := by
  have h : (l : ℝ) ≤ g := by exact_mod_cast (Nat.le_of_lt_succ hl)
  have hpos : 0 < 18 * ((g : ℝ) + 2) := by positivity
  unfold radius gap
  constructor
  · apply lt_add_of_pos_right
    positivity
  · have hfrac : 3 * ((l : ℝ)+1) / (18 * ((g : ℝ)+2)) < 1/6 := by
      apply (div_lt_iff₀ hpos).mpr
      linarith
    rw [← div_eq_mul_inv]
    linarith

/-- The root-factor comparison uses the sampled value regardless of the
size of the leading coefficient of the polynomial. -/
theorem linear_factor_ratio (z : ℂ) (t R δ : ℝ) (ht : 0 ≤ t) (hs : t + R ≤ 1)
    (hd : 0 < δ) (hgap : δ ≤ |R - ‖z‖|) :
    ‖(t : ℂ) - z‖ ≤ (1 + δ⁻¹) * |R - ‖z‖| := by
  have h := norm_sub_le (t : ℂ) z
  rw [Complex.norm_real, Real.norm_of_nonneg ht] at h
  have h1 : 1 ≤ δ⁻¹ * |R - ‖z‖| := by
    rw [← div_eq_inv_mul]
    exact (one_le_div hd).mpr hgap
  rw [add_mul, one_mul]
  linarith [neg_le_abs (R - ‖z‖)]

#print axioms exists_radius_away_from_roots
#print axioms inside_recurrence
#print axioms outside_recurrence
#print axioms inside_mass
#print axioms outside_mass
#print axioms linear_factor_ratio
end AD470
