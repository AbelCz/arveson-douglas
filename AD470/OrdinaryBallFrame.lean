import AD470.BallFrame
import AD470.BallInput
import AD470.UniformKernel

/-! Polynomial kernel frames with holomorphic scalar coefficients on ordinary Euclidean balls. -/

noncomputable section
open scoped BigOperators Matrix
namespace AD470.OrdinaryBallFrame
open LocalKernel BallFrame

def samplingRadius {k : ℕ} (hk : 0 < k) : Radius :=
  ⟨BallTaylor.sigma k,BallTaylor.sigma_pos hk,by
    have hs : 1 ≤ Real.sqrt k := Real.one_le_sqrt.mpr (by exact_mod_cast hk)
    unfold BallTaylor.sigma
    exact div_le_one_of_le₀ (by linarith) (by positivity)⟩

variable {k b s : ℕ}

theorem scale_degree_eq {t : ℂ} (ht : t ≠ 0) (p : Poly k) :
    (scalePoly k t p).totalDegree = p.totalDegree := by
  apply le_antisymm (scale_degree _ _)
  simpa only [scale_cancel ht] using scale_degree t⁻¹ (scalePoly k t p)

/-- Polynomial kernel columns and holomorphic, complex-linear coefficient
functions on the ordinary output ball. M is any pointwise upper bound for
every scalar input entry on the ordinary open unit ball. -/
structure Frame (A : Matrix (Fin b) (Fin s) (Poly k)) (δ : Radius) (L N : ℕ) (K C : ℝ)
    (X : Type*) [AddCommGroup X] [Module ℂ X] (input : X → Fin s → EuclideanSpace ℂ (Fin k) → ℂ) where
  n : ℕ
  count : n ≤ N
  P : Matrix (Fin s) (Fin n) (Poly k)
  kernel : A*P = 0
  degree : ∀ i j, (P i j).totalDegree ≤ L
  factorial : ∀ j, columnFactorial (fun i => P i j) ≤ K
  functions : X →ₗ[ℂ] (Fin n → Ball k δ.val → ℂ)
  holomorphic : ∀ H j, ∃ g : EuclideanSpace ℂ (Fin k) → ℂ,
    DifferentiableOn ℂ g (Metric.ball 0 δ.val) ∧ ∀ z : Ball k δ.val, g z.val = functions H j z
  bound : ∀ H M, (∀ i x, x ∈ Metric.ball 0 1 → ‖input H i x‖ ≤ M) →
    ∃ B : Fin n → ℝ, (∀ j z, ‖functions H j z‖ ≤ B j) ∧ ∑ j, B j ≤ C*M
  represents : ∀ H (z : Ball k δ.val) i,
    ∑ j, MvPolynomial.eval (fun t => z.val t) (P i j) * functions H j z = input H i z.val

def productRadius (σ r : Radius) : Radius :=
  ⟨σ.val*r.val,mul_pos σ.property.1 r.property.1,
   (mul_le_of_le_one_right σ.property.1.le r.property.2).trans σ.property.2⟩

theorem from_sample {A : Matrix (Fin b) (Fin s) (Poly k)} {σ r : Radius}
    {L N : ℕ} {K C : ℝ} (F : BallFrame.Frame A σ r L N K C) (hC : 0 ≤ C)
    {X : Type*} [AddCommGroup X] [Module ℂ X] (input : X → Fin s → EuclideanSpace ℂ (Fin k) → ℂ)
    (T : X →ₗ[ℂ] Inputs (A.map (scalePoly k (σ.val : ℂ))))
    (bound : ∀ H M, (∀ i x, x ∈ Metric.ball 0 1 → ‖input H i x‖ ≤ M) →
      vectorSize (T H).val ≤ s*(2:ℝ)^k*M)
    (rep : ∀ H i (x : Fin k → ℂ), (∀ t, ‖x t‖ ≤ 1) →
      value x ((T H).val i) = input H i (BallTaylor.euclidean k ((σ.val : ℂ) • x))) :
    Nonempty (Frame A (productRadius σ r) L N K (C*(s*(2:ℝ)^k)) X input) := by
  refine ⟨⟨F.n,F.count,F.P,F.kernel,F.degree,F.factorial,F.functions.comp T,?_,?_,?_⟩⟩
  · intro H j
    let f := F.coordinates (T H) j
    exact ⟨ballValue _ f,ballValue_differentiable (mul_pos σ.property.1 r.property.1) f,
      fun z => ballValue_eq_onBall (mul_pos σ.property.1 r.property.1) f z⟩
  · intro H M hm
    obtain ⟨B,hB,hb⟩ := F.uniform_bounds hC (T H) M (bound H M hm)
    exact ⟨B,hB,by simpa only [mul_assoc] using hb⟩
  · intro H z i
    refine (F.represents (T H) z i).trans ?_
    have hz := mem_ball_zero_iff.mp z.property
    have hx (t : Fin k) : ‖z.val t / (σ.val : ℂ)‖ ≤ 1 := by
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg σ.property.1.le]
      exact (div_le_one σ.property.1).mpr (((PiLp.norm_apply_le z.val t).trans hz.le).trans
        (mul_le_of_le_one_right σ.property.1.le r.property.2))
    rw [rep H i _ hx]
    congr 1
    apply PiLp.ext
    intro t
    change (σ.val : ℂ) * (z.val t / (σ.val : ℂ)) = z.val t
    field_simp [show (σ.val : ℂ) ≠ 0 by exact_mod_cast σ.property.1.ne']

/-- Ordinary-ball kernel theorem in positive complex dimension. Sections are
all bounded Fréchet-holomorphic inputs satisfying the original matrix
equation pointwise on the open unit Euclidean ball. -/
theorem uniform_positive (k m b s : ℕ) (hk : 0 < k) :
    ∃ L N : ℕ, ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ ∃ δ : Radius,
      ∀ A : Matrix (Fin b) (Fin s) (Poly k), (∀ i j, (A i j).totalDegree ≤ m) →
        Nonempty (Frame A δ L N K C (BallInput.Sections A) (fun H i => (H.val i).val)) := by
  let σ := samplingRadius hk
  obtain ⟨L,N,C,hC,r,hF⟩ := uniform_of_claim k m b s (uniform_polynomial_kernel k m b s) σ
  refine ⟨L,N,Real.sqrt (L.factorial : ℝ)*σ.val⁻¹^L*C,C*(s*(2:ℝ)^k),?_,by positivity,
    productRadius σ r,?_⟩
  · exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (inv_nonneg.mpr σ.property.1.le) _)) hC
  · intro A hA
    obtain ⟨F⟩ := hF A hA
    exact from_sample F hC _ (BallInput.sample hk A)
      (fun H _ hM => BallInput.sample_bound hk A H hM) (BallInput.sample_value hk A)

private def origin {b s : ℕ} (A : Matrix (Fin b) (Fin s) (Poly 0)) :
    BallInput.Sections A →ₗ[ℂ] (Fin s → Taylor 0) :=
  LinearMap.pi fun i => (Algebra.linearMap ℂ (Taylor 0)).comp
    ((LinearMap.proj (0 : EuclideanSpace ℂ (Fin 0))).comp
      ((BallInput.Hol 0).subtype.comp ((LinearMap.proj i).comp (BallInput.Sections A).subtype)))

private theorem origin_value {b s : ℕ} (A : Matrix (Fin b) (Fin s) (Poly 0))
    (H : BallInput.Sections A) (i : Fin s) (x : Fin 0 → ℂ) :
    value x (origin A H i) = (H.val i).val 0 :=
  (zero_variable_evaluation _ _).trans (baseValue_scalar _)

private def sampleZero {b s : ℕ} (A : Matrix (Fin b) (Fin s) (Poly 0)) :
    BallInput.Sections A →ₗ[ℂ] Inputs (A.map (scalePoly 0 (unitRadius.val : ℂ))) :=
  (origin A).codRestrict _ (by
    intro H
    change ((A.map _).map _).mulVec (origin A H) = 0
    funext i
    apply BallInput.value_unique
    intro x hx
    rw [← valueHom_apply x hx]
    simp only [Matrix.mulVec,dotProduct,map_sum,map_mul,Matrix.map_apply,valueHom_apply,
      value_polynomial,scale_eval,origin_value]
    simpa only [show (unitRadius.val : ℂ) • x = fun i => (0 : EuclideanSpace ℂ (Fin 0)) i from
      Subsingleton.elim ..] using congrFun (H.property 0 (Metric.mem_ball_self zero_lt_one)) i)

/-- The same ordinary-ball assertion with the zero-dimensional case included. -/
theorem uniform (k m b s : ℕ) :
    ∃ L N : ℕ, ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ ∃ δ : Radius,
      ∀ A : Matrix (Fin b) (Fin s) (Poly k), (∀ i j, (A i j).totalDegree ≤ m) →
        Nonempty (Frame A δ L N K C (BallInput.Sections A) (fun H i => (H.val i).val)) := by
  cases k with
  | succ k => exact uniform_positive _ m b s (Nat.succ_pos _)
  | zero =>
    obtain ⟨L,N,C,hC,r,hF⟩ :=
      uniform_of_claim 0 m b s (uniform_polynomial_kernel 0 m b s) unitRadius
    let K := Real.sqrt (L.factorial : ℝ)*unitRadius.val⁻¹^L*C
    have hK : 0 ≤ K := by dsimp [K,unitRadius]; positivity
    refine ⟨L,N,K,C*(s*(2:ℝ)^0),hK,by positivity,productRadius unitRadius r,?_⟩
    intro A hA
    obtain ⟨F⟩ := hF A hA
    refine from_sample (X := BallInput.Sections A) F hC (fun H i => (H.val i).val) (sampleZero A) ?_ ?_
    · intro H M hM
      change (∑ i, WienerConvolution.normOne (WienerRing.coeff (origin A H i))) ≤ _
      simp_rw [baseSize,show ∀ i, baseValue (origin A H i) = (H.val i).val 0 from fun _ => baseValue_scalar _]
      exact (Finset.sum_le_sum (fun i _ => hM i 0 (Metric.mem_ball_self zero_lt_one))).trans_eq (by simp)
    · intro H i x _
      exact (origin_value A H i x).trans (congrArg (H.val i).val (Subsingleton.elim ..))

end AD470.OrdinaryBallFrame
