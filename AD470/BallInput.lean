import AD470.BallTaylor
import AD470.BallFrame

/-! Convert bounded holomorphic kernel sections on the ordinary unit ball
    into normalized Taylor inputs, with a single linear coefficient operator. -/

noncomputable section
open Complex MeasureTheory Metric
open scoped BigOperators Real Matrix
namespace AD470.BallInput
open BallTaylor LocalKernel WienerRing ChartSubstitution BallFrame

private def Z (k : ℕ) : (Fin k → ℝ) → Coord k := torusMap 0 (fun _ => 1)
private theorem Z_norm {k : ℕ} (θ : Fin k → ℝ) (i : Fin k) : ‖Z k θ i‖ = 1 := torus_norm zero_le_one θ i
private theorem Z_ne {k : ℕ} (θ : Fin k → ℝ) (i : Fin k) : Z k θ i ≠ 0 :=
  norm_ne_zero_iff.mp ((Z_norm θ i).trans_ne one_ne_zero)

private theorem circle_monomial (n : ℤ) : (∮ z in C((0:ℂ),1), z^n) =
    if n = -1 then 2*Real.pi*I else 0 := by
  split_ifs with hn
  · subst n
    simpa using circleIntegral.integral_sub_inv_of_mem_ball
      (show (0:ℂ) ∈ ball 0 1 by simp)
  · simpa using circleIntegral.integral_sub_zpow_of_ne hn (0:ℂ) 0 1

private theorem torus_monomial (k : ℕ) (p : Fin k → ℤ) :
    torusIntegral (fun z => ∏ i, z i ^ p i) 0 (fun _ => 1) =
      ∏ i, (if p i = -1 then (2*Real.pi*I : ℂ) else 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hint : TorusIntegrable (fun z : Coord (k+1) => ∏ i, z i ^ p i) 0 (fun _ => 1) := by
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      apply Continuous.continuousOn
      apply continuous_finset_prod _ _
      intro i _
      exact ((continuous_apply i).comp (torus_continuous (k+1) 1)).zpow₀ _ (fun θ => Or.inl (Z_ne θ i))
    rw [torusIntegral_succ hint, Fin.prod_univ_succ]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [torusIntegral_const_mul]
    have hi := ih (p ∘ Fin.succ)
    dsimp only [Function.comp_apply] at hi
    change (∮ z in C((0:ℂ),1), z ^ p 0 * torusIntegral (fun y : Coord k => ∏ i, y i ^ p i.succ) 0 (fun _ => 1)) = _
    rw [hi]
    rw [show (∮ z in C((0:ℂ),1), z^(p 0) * ∏ i : Fin k,
          (if p i.succ = -1 then (2*Real.pi*I : ℂ) else 0)) =
        (∏ i : Fin k, (if p i.succ = -1 then (2*Real.pi*I : ℂ) else 0)) *
          (∮ z in C((0:ℂ),1), z^(p 0)) from by simp_rw [mul_comm ( _ ^ _) _]; apply circleIntegral.integral_const_mul]
    rw [circle_monomial, mul_comm]

private theorem moment {k : ℕ} (a b : Multi k) :
    torusIntegral (fun z => ∏ i, z i ^ ((b i : ℤ) - a i - 1)) 0 (fun _ => 1) =
      if a = b then (2*Real.pi*I : ℂ)^k else 0 := by
  rw [torus_monomial]
  split_ifs with h
  · subst b
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp (show (fun i => a i) ≠ fun i => b i from
      fun eq => h (DFunLike.ext' eq))
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact if_neg (by omega)

/-- Unit-polytorus values distinguish positive Wiener arrays. -/
theorem value_unique {k : ℕ} {F : Taylor k} (hf : ∀ x, (∀ i, ‖x i‖ ≤ 1) → value x F = 0) : F = 0 := by
  apply WienerRing.ext
  intro a
  let T (b : Multi k) (z : Coord k) := coeff F b * ∏ i, z i ^ ((b i : ℤ) - a i - 1)
  have hc (b : Multi k) : Continuous (fun θ => T b (Z k θ)) := by
    apply continuous_const.mul
    apply continuous_finset_prod _ _
    intro i _
    exact ((continuous_apply i).comp (torus_continuous k 1)).zpow₀ _ (fun θ => Or.inl (Z_ne θ i))
  have hbound (b : Multi k) (θ : Fin k → ℝ) : ‖T b (Z k θ)‖ ≤ ‖coeff F b‖ := by
    simp [T, norm_mul, norm_prod, norm_zpow, Z_norm]
  have hsum (θ : Fin k → ℝ) : HasSum (fun b => T b (Z k θ)) 0 := by
    let z := Z k θ
    let K := ∏ i, (z i)^(-(a i : ℤ)-1)
    have hz (i : Fin k) : ‖z i‖ ≤ 1 := (Z_norm θ i).le
    have hval := (evaluation_absolutely_summable F z hz).of_norm.hasSum
    change HasSum _ (value z F) at hval
    rw [hf z hz] at hval
    have hterm := hval.mul_right K
    rw [zero_mul] at hterm
    apply hterm.congr_fun
    intro b
    symm
    unfold T
    change coeff F b * (∏ i, z i ^ (b i)) * K = _
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [← zpow_natCast (z i), ← zpow_add₀ (Z_ne θ i)]
    congr 1
    omega
  have h := torus_hasSum (f := fun _ => (0:ℂ)) zero_le_one hc hbound (abs_coeff F) hsum
  have hzero : torusIntegral (fun _ : Coord k => (0:ℂ)) 0 (fun _ => 1) = 0 := by simp [torusIntegral]
  rw [hzero] at h
  have momentTerm (b : Multi k) : torusIntegral (T b) 0 (fun _ => 1) =
      if a = b then coeff F a * (2*Real.pi*I : ℂ)^k else 0 := by
    unfold T
    rw [torusIntegral_const_mul, moment]
    split_ifs with he
    · rw [he]
    · simp
  simp_rw [momentTerm] at h
  have key := h.tsum_eq
  simp_rw [show ∀ b : Multi k, (a = b) = (b = a) from fun _ => propext eq_comm] at key
  rw [tsum_ite_eq] at key
  exact (mul_eq_zero.mp key).resolve_right (by simp [Real.pi_ne_zero])

/-- Bounded scalar functions holomorphic on the open Euclidean unit ball. -/
def Hol (k : ℕ) : Submodule ℂ (EuclideanSpace ℂ (Fin k) → ℂ) where
  carrier := {f | DifferentiableOn ℂ f (ball 0 1) ∧ ∃ M : ℝ, ∀ z ∈ ball 0 1, ‖f z‖ ≤ M}
  zero_mem' := ⟨differentiableOn_const _, 0, fun _ _ => by simp⟩
  add_mem' := by
    rintro f g ⟨df,M,hM⟩ ⟨dg,N,hN⟩
    exact ⟨df.add dg, M+N, fun z hz => (norm_add_le _ _).trans (add_le_add (hM z hz) (hN z hz))⟩
  smul_mem' := by
    rintro c f ⟨df,M,hM⟩
    refine ⟨df.const_smul c, ‖c‖*M, fun z hz => ?_⟩
    simpa only [Pi.smul_apply, norm_smul] using mul_le_mul_of_nonneg_left (hM z hz) (norm_nonneg c)

/-- The coefficient normalization puts the scaled convergent series into the unit Wiener space. -/
def ofBall {k : ℕ} (hk : 0 < k) (f : Hol k) : Taylor k :=
  WienerNeumann.pack (fun a => ((sigma k : ℂ)^(∑ i, a i)) * cauchyCoeff (2*sigma k) (f.val ∘ euclidean k) a) (by
    obtain ⟨M,hM⟩ := f.property.2
    unfold WienerConvolution.AbsolutelySummable
    simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (sigma_pos hk).le,
      mul_comm ((sigma k)^_) _] using (ball_coeff_sum hk f.val hM).1)

theorem ofBall_norm {k : ℕ} (hk : 0 < k) (f : Hol k) {M : ℝ} (hM : ∀ z ∈ ball 0 1, ‖f.val z‖ ≤ M) :
    WienerConvolution.normOne (coeff (ofBall hk f)) ≤ 2^k*M := by
  change (∑' a : Multi k, ‖(sigma k : ℂ)^(∑ i, a i) * _‖) ≤ _
  simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (sigma_pos hk).le,
    mul_comm ((sigma k)^_) _, mul_comm M _] using (ball_coeff_sum hk f.val hM).2

theorem ofBall_value {k : ℕ} (hk : 0 < k) (f : Hol k) (x : Coord k) (hx : ∀ i, ‖x i‖ ≤ 1) :
    value x (ofBall hk f) = f.val (euclidean k ((sigma k : ℂ) • x)) := by
  let z := (sigma k : ℂ) • x
  have hz (i : Fin k) : ‖z i‖ ≤ sigma k := by
    simp only [z, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sigma_pos hk).le]
    exact mul_le_of_le_one_right (sigma_pos hk).le (hx i)
  obtain ⟨M,hM⟩ := f.property.2
  rw [← (ball_coeff_hasSum hk f.val f.property.1 hM z hz).tsum_eq]
  apply tsum_congr
  intro a
  change ((sigma k : ℂ)^(∑ i, a i) * _) * (∏ i, x i^a i) =
    _ * ∏ i, (((sigma k : ℂ) * x i) ^ a i)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

private theorem value_ext {k : ℕ} {F G : Taylor k}
    (hg : ∀ x, (∀ i, ‖x i‖ ≤ 1) → value x F = value x G) : F = G := by
  apply sub_eq_zero.mp
  apply value_unique
  intro x hx
  simp only [← valueHom_apply x hx, map_sub, sub_eq_zero]
  simpa only [valueHom_apply] using hg x hx

def ofBallLinear {k : ℕ} (hk : 0 < k) : Hol k →ₗ[ℂ] Taylor k where
  toFun := ofBall hk
  map_add' f g := by
    apply value_ext
    intro x hx
    rw [ofBall_value hk _ x hx, ← valueHom_apply x hx, map_add, valueHom_apply, valueHom_apply,
      ofBall_value hk _ x hx, ofBall_value hk _ x hx]
    rfl
  map_smul' c f := by
    apply value_ext
    intro x hx
    rw [ofBall_value hk _ x hx]
    rw [← valueHom_apply x hx]
    change _ = valueLinear x hx (c • ofBall hk f)
    rw [(valueLinear x hx).map_smul]
    change _ = c * valueHom x hx (ofBall hk f)
    rw [valueHom_apply, ofBall_value hk _ x hx]
    rfl

/-- Holomorphic section vectors satisfying the polynomial kernel equation at every ball point. -/
def Sections {k b s : ℕ} (A : Matrix (Fin b) (Fin s) (Poly k)) :
    Submodule ℂ (Fin s → Hol k) where
  carrier := {H | ∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin k)) 1,
    (A.map (MvPolynomial.eval (fun i => z i))).mulVec (fun i => (H i).val z) = 0}
  zero_mem' := by
    intro z _
    exact Matrix.mulVec_zero _
  add_mem' := by
    intro H G hH hG z hz
    change (A.map _).mulVec ((fun i => (H i).val z) + fun i => (G i).val z) = 0
    rw [Matrix.mulVec_add, hH z hz, hG z hz, add_zero]
  smul_mem' := by
    intro c H hH z hz
    change (A.map _).mulVec (c • fun i => (H i).val z) = 0
    rw [Matrix.mulVec_smul, hH z hz, smul_zero]

private theorem sample_mem {k b s : ℕ} (hk : 0 < k) (A : Matrix (Fin b) (Fin s) (Poly k))
    (H : Sections A) :
    (fun i => ofBall hk (H.val i)) ∈ Inputs (A.map (scalePoly k (sigma k : ℂ))) := by
  change (((A.map _).map _).mulVec (fun i => ofBall hk (H.val i))) = 0
  funext r
  apply value_unique
  intro x hx
  let z := euclidean k ((sigma k : ℂ) • x)
  have hz : z ∈ ball 0 1 := by
    apply closed_polydisk_in_unit_ball hk
    intro i
    change ‖(sigma k : ℂ) * x i‖ ≤ 2*sigma k
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sigma_pos hk).le]
    exact (mul_le_of_le_one_right (sigma_pos hk).le (hx i)).trans (by linarith [sigma_pos hk])
  have he := congrFun (H.property z hz) r
  rw [← valueHom_apply x hx]
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, valueHom_apply,
    value_polynomial, scale_eval, ofBall_value hk _ x hx]
  exact he

/-- One complex-linear choice of normalized Taylor coefficients on the entire kernel. -/
def sample {k b s : ℕ} (hk : 0 < k) (A : Matrix (Fin b) (Fin s) (Poly k)) :
    Sections A →ₗ[ℂ] Inputs (A.map (scalePoly k (sigma k : ℂ))) :=
  ((LinearMap.pi (fun i => ((ofBallLinear hk).comp (LinearMap.proj i)))).comp
    (Sections A).subtype).codRestrict _ (sample_mem hk A)

theorem sample_value {k b s : ℕ} (hk : 0 < k) (A : Matrix (Fin b) (Fin s) (Poly k))
    (H : Sections A) (i : Fin s) (x : Coord k) (hx : ∀ t, ‖x t‖ ≤ 1) :
    value x ((sample hk A H).val i) = (H.val i).val (euclidean k ((sigma k : ℂ) • x)) :=
  ofBall_value hk (H.val i) x hx

theorem sample_bound {k b s : ℕ} (hk : 0 < k) (A : Matrix (Fin b) (Fin s) (Poly k))
    (H : Sections A) {M : ℝ} (hM : ∀ i z, z ∈ ball 0 1 → ‖(H.val i).val z‖ ≤ M) :
    vectorSize (sample hk A H).val ≤ (s:ℝ)*2^k*M := by
  simp only [vectorSize]
  calc
    _ ≤ ∑ _ : Fin s, (2:ℝ)^k*M := Finset.sum_le_sum (fun i _ => ofBall_norm hk _ (hM i))
    _ = _ := by simp [mul_assoc]

end AD470.BallInput
