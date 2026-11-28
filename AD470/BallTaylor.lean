import Mathlib.MeasureTheory.Integral.TorusIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Cauchy coefficients on the coordinate torus inside an ordinary Euclidean ball. -/

noncomputable section
open Complex MeasureTheory Metric
open scoped BigOperators Real
namespace AD470.BallTaylor

abbrev Coord (k : ℕ) := Fin k → ℂ
abbrev Multi (k : ℕ) := Fin k →₀ ℕ

/-- The coefficient with exponent a given by the normalized multivariate Cauchy integral. -/
def cauchyCoeff {k : ℕ} (R : ℝ) (f : Coord k → ℂ) (a : Multi k) : ℂ :=
  ((2 * Real.pi * I : ℂ) ^ k)⁻¹ *
    torusIntegral (fun z => (∏ i, (z i)⁻¹ ^ (a i) * (z i)⁻¹) * f z) 0 (fun _ => R)

theorem torus_norm {k : ℕ} {R : ℝ} (hR : 0 ≤ R) (θ : Fin k → ℝ) (i : Fin k) :
    ‖torusMap 0 (fun _ => R) θ i‖ = R := by
  simp [torusMap, abs_of_nonneg hR]

theorem cauchyCoeff_bound {k : ℕ} {R M : ℝ} (hR : 0 < R) (f : Coord k → ℂ)
    (hf : ∀ θ, ‖f (torusMap 0 (fun _ => R) θ)‖ ≤ M) (a : Multi k) :
    ‖cauchyCoeff R f a‖ ≤ M * (R⁻¹) ^ (∑ i, a i) := by
  let F (z : Coord k) := (∏ i, (z i)⁻¹ ^ (a i) * (z i)⁻¹) * f z
  have hF (θ : Fin k → ℝ) :
      ‖F (torusMap 0 (fun _ => R) θ)‖ ≤ ((R⁻¹) ^ (∑ i, a i) * (R⁻¹)^k) * M := by
    simp only [F, norm_mul, norm_prod, norm_pow, norm_inv, torus_norm hR.le,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Fin.prod_const]
    exact mul_le_mul_of_nonneg_left (hf θ) (by positivity)
  have hb := norm_torusIntegral_le_of_norm_le_const hF
  have hn : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
    simp [norm_mul, Real.pi_pos.le]
  rw [cauchyCoeff, norm_mul, norm_inv, norm_pow, hn]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
  simp only [abs_of_pos hR, Fin.prod_const, inv_pow]
  field_simp
  ring

private theorem geometric_coord (k : ℕ) :
    HasSum (fun a : Fin k → ℕ => (1/2 : ℝ) ^ (∑ i, a i)) (2^k : ℝ) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hg : HasSum (fun n : ℕ => (1/2 : ℝ)^n) 2 := by
      convert hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
        (show (1/2 : ℝ) < 1 by norm_num) using 1
      norm_num
    have hs := hg.summable.mul_of_nonneg ih.summable (fun _ => by positivity) (fun _ => by positivity)
    have hp := hg.mul ih hs
    rw [← (Fin.consEquiv (fun _ : Fin (k+1) => ℕ)).hasSum_iff]
    convert hp using 1
    · funext p
      simp [Fin.consEquiv, Fin.sum_univ_succ, pow_add]
    · ring

theorem geometric_sum (k : ℕ) :
    HasSum (fun a : Multi k => (1/2 : ℝ) ^ (∑ i, a i)) (2^k : ℝ) :=
  (Finsupp.equivFunOnFinite.hasSum_iff (f := fun a : Fin k → ℕ => (1/2 : ℝ) ^ (∑ i, a i))).mpr
    (geometric_coord k)

/-- Weighted absolute coefficient sum at half of the contour radius. -/
theorem weighted_coeff_sum {k : ℕ} {M R : ℝ} (hR : 0 < R) (f : Coord k → ℂ)
    (hf : ∀ θ, ‖f (torusMap 0 (fun _ => R) θ)‖ ≤ M) :
    let mass (a : Multi k) := ‖cauchyCoeff R f a‖ * (R/2)^(∑ i, a i)
    Summable mass ∧ ∑' a, mass a ≤ M * 2^k := by
  dsimp only
  have major (a : Multi k) : ‖cauchyCoeff R f a‖ * (R/2)^(∑ i, a i) ≤
      M * (1/2 : ℝ)^(∑ i, a i) := by
    refine (mul_le_mul_of_nonneg_right (cauchyCoeff_bound hR f hf a) (by positivity)).trans_eq ?_
    rw [mul_assoc, ← mul_pow]
    congr 2
    field_simp
  have hsum := (geometric_sum k).mul_left M
  have hmass := Summable.of_nonneg_of_le (fun _ => by positivity) major hsum.summable
  exact ⟨hmass, (hmass.tsum_le_tsum major hsum.summable).trans_eq hsum.tsum_eq⟩

/-- First coefficient radius for the ordinary unit ball in positive dimension. -/
def sigma (k : ℕ) : ℝ := 1/(4*Real.sqrt k)

theorem sigma_pos {k : ℕ} (hk : 0 < k) : 0 < sigma k := by
  unfold sigma
  positivity

theorem closed_polydisk_in_unit_ball {k : ℕ} (hk : 0 < k) (z : EuclideanSpace ℂ (Fin k))
    (hz : ∀ i, ‖z i‖ ≤ 2*sigma k) : z ∈ ball 0 1 := by
  have hroot := Real.sq_sqrt (show 0 ≤ (k:ℝ) by positivity)
  have hrootpos : 0 < Real.sqrt (k:ℝ) := by positivity
  have hsum : (∑ i, ‖z i‖^2) ≤ (k:ℝ) * (2*sigma k)^2 := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hz i) 2)
  have hval : (k:ℝ) * (2*sigma k)^2 = 1/4 := by
    unfold sigma
    field_simp
    nlinarith
  rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)]
  rw [hval] at hsum
  linarith

abbrev euclidean (k : ℕ) : Coord k ≃L[ℂ] EuclideanSpace ℂ (Fin k) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin k => ℂ)).symm

/-- At sigma, the torus coefficients of a ball-bounded input have mass at most 2^k M. -/
theorem ball_coeff_sum {k : ℕ} (hk : 0 < k) {M : ℝ} (f : EuclideanSpace ℂ (Fin k) → ℂ)
    (hf : ∀ z ∈ ball 0 1, ‖f z‖ ≤ M) :
    let c := cauchyCoeff (2*sigma k) (f ∘ euclidean k)
    let mass (a : Multi k) := ‖c a‖ * (sigma k)^(∑ i, a i)
    Summable mass ∧ ∑' a, mass a ≤ M*2^k := by
  have hp := sigma_pos hk
  have hb (θ : Fin k → ℝ) :
      ‖(f ∘ euclidean k) (torusMap 0 (fun _ => 2*sigma k) θ)‖ ≤ M := by
    apply hf
    apply closed_polydisk_in_unit_ball hk
    intro i
    exact (torus_norm (by positivity) θ i).le
  simpa only [show 2*sigma k/2 = sigma k by ring] using
    weighted_coeff_sum (show 0 < 2*sigma k by positivity) (f ∘ euclidean k) hb

def disc {k : ℕ} (R : ℝ) : Set (Coord k) := {z | ∀ i, ‖z i‖ ≤ R}

theorem torus_continuous (k : ℕ) (R : ℝ) :
    Continuous (torusMap (0 : Coord k) (fun _ => R)) := by
  apply continuous_pi
  intro i
  unfold torusMap
  fun_prop

private theorem map_mem_disc {k : ℕ} {R : ℝ} (hR : 0 ≤ R) (θ : Fin k → ℝ) :
    torusMap 0 (fun _ => R) θ ∈ disc R := fun i => (torus_norm hR θ i).le

private theorem torus_cauchy_integrable {k : ℕ} {R : ℝ} (hR : 0 < R) (w : Coord k)
    (hw : ∀ i, ‖w i‖ < R) (f : Coord k → ℂ) (hf : ContinuousOn f (disc R)) :
    TorusIntegrable (fun z => (∏ i, (z i - w i)⁻¹) * f z) 0 (fun _ => R) := by
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  apply ContinuousOn.mul
  · apply Continuous.continuousOn
    apply continuous_finset_prod _ _
    intro i _
    apply Continuous.inv₀ _ _
    · exact ((continuous_apply i).comp (torus_continuous k R)).sub continuous_const
    · intro θ h
      have h' := sub_eq_zero.mp h
      exact (hw i).ne (h' ▸ torus_norm hR.le θ i)
  · exact hf.comp (torus_continuous k R).continuousOn (fun x _ => map_mem_disc hR.le x)

private theorem cons_tail_differentiable {k : ℕ} (z : ℂ) :
    Differentiable ℂ (fun v : Coord k => Fin.cons (α := fun _ : Fin (k+1) => ℂ) z v) := by
  apply differentiable_pi.mpr
  intro i
  refine Fin.cases ?_ (fun t => ?_) i
  · exact differentiable_const z
  · exact differentiable_apply t

private theorem cons_head_differentiable {k : ℕ} (v : Coord k) :
    Differentiable ℂ (fun z : ℂ => Fin.cons (α := fun _ : Fin (k+1) => ℂ) z v) := by
  apply differentiable_pi.mpr
  intro i
  refine Fin.cases ?_ (fun t => ?_) i
  · exact differentiable_id
  · exact differentiable_const (v t)

private theorem cons_disc {k : ℕ} {R : ℝ} {z : ℂ} {v : Coord k} (hz : ‖z‖ ≤ R)
    (hv : v ∈ disc R) : Fin.cons z v ∈ disc R := fun i => Fin.cases hz (fun t => hv t) i

/-- The multidimensional Cauchy formula on a closed polydisk,
    by Fubini and mathlib's one-dimensional circle formula. -/
theorem torus_cauchy {k : ℕ} {R : ℝ} (hR : 0 < R) (w : Coord k) (hw : ∀ i, ‖w i‖ < R)
    (f : Coord k → ℂ) (hf : DifferentiableOn ℂ f (disc R)) :
    torusIntegral (fun z => (∏ i, (z i - w i)⁻¹) * f z) 0 (fun _ => R) =
      (2 * Real.pi * I : ℂ)^k * f w := by
  induction k with
  | zero => simp [Subsingleton.elim w 0]
  | succ k ih =>
    let v : Coord k := w ∘ Fin.succ
    let g (z : ℂ) := f (Fin.cons z v)
    have hv (i : Fin k) : ‖v i‖ < R := hw i.succ
    have hg : DifferentiableOn ℂ g (closedBall 0 R) :=
      hf.comp (cons_head_differentiable v).differentiableOn fun z hz =>
        cons_disc (mem_closedBall_zero_iff.mp hz) (fun i => (hv i).le)
    have h0 : w 0 ∈ ball 0 R := mem_ball_zero_iff.mpr (hw 0)
    have hc := hg.circleIntegral_sub_inv_smul h0
    rw [torusIntegral_succ (torus_cauchy_integrable hR w hw f hf.continuousOn)]
    calc
      _ = circleIntegral (fun z => (2 * Real.pi * I : ℂ)^k * ((z - w 0)⁻¹ * g z)) 0 R := by
        apply circleIntegral.integral_congr hR.le
        intro z hz
        have hzR : ‖z‖ ≤ R := (mem_sphere_zero_iff_norm.mp hz).le
        have htail : DifferentiableOn ℂ (fun y : Coord k => f (Fin.cons z y)) (disc R) :=
          hf.comp (cons_tail_differentiable z).differentiableOn (fun _ hy => cons_disc hzR hy)
        change torusIntegral (fun y : Coord k => _ * f (Fin.cons z y)) 0 (fun _ => R) = _
        simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc]
        rw [torusIntegral_const_mul]
        rw [show (∯ y in T((0 : Coord k), (fun _ => R)),
               (∏ i, (y i - w i.succ)⁻¹) * f (Fin.cons z y)) =
            (2 * Real.pi * I : ℂ)^k * f (Fin.cons z v) from ih v hv _ htail]
        dsimp [g]
        ring
      _ = _ := by
        rw [circleIntegral.integral_const_mul, show (∮ z in C((0:ℂ), R), (z - w 0)⁻¹ * g z) =
           (2*Real.pi*I : ℂ) * g (w 0) from hc]
        have he : Fin.cons (w 0) v = w := Fin.cons_self_tail w
        simp only [g, he, pow_succ]
        ring

private theorem coord_major {k : ℕ} {z : Coord k} (hz : ∀ i, ‖z i‖ ≤ 1/2) (a : Fin k → ℕ) :
    ‖∏ i, z i ^ a i‖ ≤ (1/2 : ℝ)^(∑ i, a i) := by
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hz i) _)

private theorem complex_geometric_coord {k : ℕ} (z : Coord k) (hz : ∀ i, ‖z i‖ ≤ 1/2) :
    HasSum (fun a : Fin k → ℕ => ∏ i, z i ^ a i) (∏ i, (1-z i)⁻¹) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let v : Coord k := z ∘ Fin.succ
    have hv (i : Fin k) : ‖v i‖ ≤ 1/2 := hz i.succ
    have hg := hasSum_geometric_of_norm_lt_one (lt_of_le_of_lt (hz 0) (by norm_num))
    have hg' : Summable (fun n : ℕ => ‖z 0 ^ n‖) := by
      simp only [norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg _) (lt_of_le_of_lt (hz 0) (by norm_num))
    have hs : Summable (fun a : Fin k → ℕ => (1/2:ℝ)^(∑ i, a i)) :=
      (Finsupp.equivFunOnFinite.summable_iff (f := fun a : Fin k → ℕ => (1/2:ℝ)^(∑ i, a i))).mp
        (geometric_sum k).summable
    have hs' := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (coord_major hv) hs
    have hp := hg.mul (ih v hv) (summable_mul_of_summable_norm
      (f := fun n : ℕ => z 0 ^ n) (g := fun a : Fin k → ℕ => ∏ i, v i ^ a i) hg' hs')
    rw [← (Fin.consEquiv (fun _ : Fin (k+1) => ℕ)).hasSum_iff]
    convert hp using 1
    · funext p
      simp [Fin.consEquiv, Fin.prod_univ_succ, v]
    · rw [Fin.prod_univ_succ]
      rfl

private theorem complex_geometric {k : ℕ} (z : Coord k) (hz : ∀ i, ‖z i‖ ≤ 1/2) :
    HasSum (fun a : Multi k => ∏ i, z i ^ a i) (∏ i, (1-z i)⁻¹) :=
  (Finsupp.equivFunOnFinite.hasSum_iff (f := fun a : Fin k → ℕ => ∏ i, z i ^ a i)).mpr
    (complex_geometric_coord z hz)

/-- Interchange an absolutely, uniformly dominated series with the torus integral. -/
theorem torus_hasSum {k : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {F : Multi k → Coord k → ℂ} {f : Coord k → ℂ} {B : Multi k → ℝ}
    (hC : ∀ a, Continuous (fun θ => F a (torusMap 0 (fun _ => R) θ)))
    (hB : ∀ a θ, ‖F a (torusMap 0 (fun _ => R) θ)‖ ≤ B a) (hS : Summable B)
    (hlim : ∀ θ, HasSum (fun a => F a (torusMap 0 (fun _ => R) θ))
        (f (torusMap 0 (fun _ => R) θ))) :
    HasSum (fun a => torusIntegral (F a) 0 (fun _ => R)) (torusIntegral f 0 (fun _ => R)) := by
  letI : Countable (Multi k) := Finsupp.equivFunOnFinite.injective.countable
  let S := Set.Icc (0 : Fin k → ℝ) (fun _ => 2 * Real.pi)
  let μ := (volume : Measure (Fin k → ℝ)).restrict S
  let J (θ : Fin k → ℝ) : ℂ := ∏ i, (R:ℂ) * exp (θ i * I) * I
  have hJ : Continuous J := by dsimp [J]; fun_prop
  have hJn (θ : Fin k → ℝ) : ‖J θ‖ = R^k := by simp [J, norm_mul, abs_of_nonneg hR]
  have hfinite : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have hs := hS.mul_left (R^k)
  apply hasSum_integral_of_dominated_convergence (μ := μ) (fun a (_ : Fin k → ℝ) => R^k * B a)
  · intro a
    exact (hJ.mul (hC a)).aestronglyMeasurable
  · intro a
    apply Filter.Eventually.of_forall
    intro θ
    change ‖J θ * _‖ ≤ _
    rw [norm_mul, hJn]
    exact mul_le_mul_of_nonneg_left (hB a θ) (by positivity)
  · exact Filter.Eventually.of_forall (fun _ => hs)
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun θ => (hlim θ).mul_left (J θ)

/-- Reconstruction by the multi-index Cauchy expansion all the way to the half-radius boundary. -/
theorem cauchyCoeff_hasSum {k : ℕ} {R M : ℝ} (hR : 0 < R) (w : Coord k)
    (hw : ∀ i, ‖w i‖ ≤ R/2) (f : Coord k → ℂ) (hd : DifferentiableOn ℂ f (disc R))
    (hb : ∀ θ, ‖f (torusMap 0 (fun _ => R) θ)‖ ≤ M) :
    HasSum (fun a : Multi k => cauchyCoeff R f a * ∏ i, w i ^ a i) (f w) := by
  let Z := torusMap (0 : Coord k) (fun _ => R)
  let V (z : Coord k) := ∏ i, (z i)⁻¹
  let F (a : Multi k) (z : Coord k) := (∏ i, (w i / z i)^a i) * V z * f z
  have hZ : Continuous Z := by
    apply continuous_pi
    intro i
    dsimp [Z, torusMap]
    fun_prop
  have hn (θ : Fin k → ℝ) (i : Fin k) : ‖Z θ i‖ = R := torus_norm hR.le θ i
  have hne (θ : Fin k → ℝ) (i : Fin k) : Z θ i ≠ 0 :=
    norm_ne_zero_iff.mp ((hn θ i).trans_ne hR.ne')
  have hz (θ : Fin k → ℝ) (i : Fin k) : ‖w i / Z θ i‖ ≤ 1/2 := by
    rw [norm_div, hn, div_le_iff₀ hR]
    linarith [hw i]
  have hc : Continuous (fun θ => f (Z θ)) :=
    continuous_iff_continuousOn_univ.mpr (hd.continuousOn.comp hZ.continuousOn
      (fun θ _ i => (hn θ i).le))
  have hcont (a : Multi k) : Continuous (fun θ => F a (Z θ)) := by
    apply Continuous.mul _ hc
    apply Continuous.mul
    · apply continuous_finset_prod _ _
      intro i _
      exact (continuous_const.div ((continuous_apply i).comp hZ) (fun θ => hne θ i)).pow _
    · apply continuous_finset_prod _ _
      intro i _
      exact ((continuous_apply i).comp hZ).inv₀ (fun θ => hne θ i)
  have hbound (a : Multi k) (θ : Fin k → ℝ) : ‖F a (Z θ)‖ ≤
      ((1/2:ℝ)^(∑ i, a i) * (R⁻¹)^k) * M := by
    have hv : ‖V (Z θ)‖ = (R⁻¹)^k := by simp only [V, norm_prod, norm_inv, hn, Fin.prod_const]
    simp only [F, norm_mul, hv]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (coord_major (hz θ) _) (by positivity)) (hb θ)
      (norm_nonneg _) (by positivity)
  have hpoint (θ : Fin k → ℝ) : HasSum (fun a => F a (Z θ))
      ((∏ i, (Z θ i - w i)⁻¹) * f (Z θ)) := by
    have hseries := ((complex_geometric _ (hz θ)).mul_right (V (Z θ))).mul_right (f (Z θ))
    convert hseries using 1
    congr 1
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hzw : Z θ i - w i ≠ 0 := by
      intro h
      have hbad := congrArg norm (sub_eq_zero.mp h)
      rw [hn] at hbad
      linarith [hw i]
    field_simp [V, hne θ i, hzw]
  have hseries := torus_hasSum (f := fun z => (∏ i, (z i - w i)⁻¹) * f z) hR.le hcont hbound (((geometric_sum k).summable.mul_right _).mul_right _) hpoint
  let D := (2 * Real.pi * I : ℂ)^k
  have hD : D ≠ 0 := by simp [D, Real.pi_ne_zero]
  have hstrict (i : Fin k) : ‖w i‖ < R := lt_of_le_of_lt (hw i) (by linarith)
  rw [torus_cauchy hR w hstrict f hd] at hseries
  have hnormalized := hseries.mul_left D⁻¹
  change HasSum _ (D⁻¹ * (D * f w)) at hnormalized
  rw [inv_mul_cancel_left₀ hD] at hnormalized
  apply hnormalized.congr_fun
  intro a
  have hF : F a = fun z => (∏ i, w i ^ a i) * ((∏ i, (z i)⁻¹ ^ a i * (z i)⁻¹) * f z) := by
    funext z
    simp only [F, V, div_eq_mul_inv, mul_pow, Finset.prod_mul_distrib]
    ring
  rw [hF, torusIntegral_const_mul]
  dsimp [D, cauchyCoeff]
  ring

/-- Scalar holomorphic ball input is represented by the same coefficients
    that satisfy ball_coeff_sum, on the entire closed inner polydisk. -/
theorem ball_coeff_hasSum {k : ℕ} (hk : 0 < k) {M : ℝ} (f : EuclideanSpace ℂ (Fin k) → ℂ)
    (hd : DifferentiableOn ℂ f (ball 0 1)) (hf : ∀ z ∈ ball 0 1, ‖f z‖ ≤ M)
    (w : Coord k) (hw : ∀ i, ‖w i‖ ≤ sigma k) :
    HasSum (fun a : Multi k => cauchyCoeff (2*sigma k) (f ∘ euclidean k) a *
      ∏ i, w i ^ a i) (f (euclidean k w)) := by
  have hp := sigma_pos hk
  have hR : 0 < 2*sigma k := by positivity
  apply cauchyCoeff_hasSum hR w (fun i => by simpa only [show 2*sigma k/2 = sigma k by ring] using hw i)
    (f ∘ euclidean k) (hd.comp (euclidean k).differentiable.differentiableOn
      (fun z hz => closed_polydisk_in_unit_ball hk _ hz)) (M := M)
  intro θ
  apply hf
  exact closed_polydisk_in_unit_ball hk _ (fun i => (torus_norm hR.le θ i).le)

end AD470.BallTaylor
