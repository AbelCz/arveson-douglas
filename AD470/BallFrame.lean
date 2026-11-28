import AD470.ReturnChart
import AD470.LocalKernelBase
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Transfer of a uniform positive Wiener kernel frame to an ordinary
Euclidean ball, with fixed polynomial columns and linear scalar coefficients. -/

noncomputable section
open scoped BigOperators Matrix
namespace AD470.BallFrame
open LocalKernel ChartSubstitution PowerSeriesWiener SimplexSampling
open WienerRing WienerSubstitution WienerConvolution ReturnChart

variable {k s b : ℕ}

def value (x : Fin k → ℂ) (F : Taylor k) : ℂ :=
  ∑' a, coeff F a * monomialValue x a

private def constantPolys (x : Fin k → ℂ) (i : Fin k) : LocalKernel.Poly 0 := MvPolynomial.C (x i)

private theorem constants_fit {x : Fin k → ℂ} (hx : ∀ i, ‖x i‖ ≤ 1) (i : Fin k) :
    coeffNorm (fun _ => 1) (constantPolys x i) ≤ 1 := by
  simpa only [constantPolys,coeffNorm_C] using hx i

/-- Evaluation on the closed unit polydisk is a ring homomorphism. -/
def valueHom (x : Fin k → ℂ) (hx : ∀ i, ‖x i‖ ≤ 1) : Taylor k →+* ℂ :=
  baseValue.comp (hom (constantPolys x) (constants_fit hx))

theorem valueHom_apply (x : Fin k → ℂ) (hx : ∀ i, ‖x i‖ ≤ 1) (F : Taylor k) :
    valueHom x hx F = value x F := by
  have he := series_substitution_eval (z := (0 : Fin 0 → ℂ)) (r := fun _ => 1) (fun i => Fin.elim0 i)
    (fun _ => 1) (constantPolys x) (constants_fit hx) (coeff F)
    (by simpa [ChartSubstitution.weight] using abs_coeff F)
  change baseValue (hom (constantPolys x) (constants_fit hx) F) = _
  rw [← zero_variable_evaluation (hom (constantPolys x) (constants_fit hx) F) 0]
  simpa [value,constantPolys] using he

theorem value_bound (x : Fin k → ℂ) (hx : ∀ i, ‖x i‖ ≤ 1) (F : Taylor k) :
    ‖value x F‖ ≤ normOne (coeff F) := by
  rw [← valueHom_apply x hx,valueHom,RingHom.comp_apply,← baseSize]
  exact hom_contractive _ _ _

theorem value_polynomial (x : Fin k → ℂ) (p : LocalKernel.Poly k) :
    value x (ofPolynomial _ p) = MvPolynomial.eval x p := (eval_as_tsum p x).symm

def valueLinear (x : Fin k → ℂ) (hx : ∀ i, ‖x i‖ ≤ 1) : Taylor k →ₗ[ℂ] ℂ where
  toFun := valueHom x hx
  map_add' := map_add _
  map_smul' a H := by
    simp only [Algebra.smul_def,map_mul,RingHom.id_apply]
    congr 1
    change valueHom x hx (ofPolynomial _ (MvPolynomial.C a)) = _
    rw [valueHom_apply,value_polynomial,MvPolynomial.eval_C]
    rfl

abbrev Ball (k : ℕ) (r : ℝ) := ↥(Metric.ball (0 : EuclideanSpace ℂ (Fin k)) r)

def normalized {r : ℝ} (z : Ball k r) : Fin k → ℂ := fun i => z.val i / (r : ℂ)

theorem normalized_bounded {r : ℝ} (hr : 0 < r) (z : Ball k r) (i : Fin k) :
    ‖normalized z i‖ ≤ 1 := by
  rw [normalized,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le]
  exact (div_le_one hr).mpr ((PiLp.norm_apply_le z.val i).trans (mem_ball_zero_iff.mp z.property).le)

def onBall {r : ℝ} (hr : 0 < r) : Taylor k →ₗ[ℂ] (Ball k r → ℂ) :=
  LinearMap.pi fun z => valueLinear (normalized z) (normalized_bounded hr z)

theorem onBall_bound {r : ℝ} (hr : 0 < r) (F : Taylor k) (z : Ball k r) :
    ‖onBall hr F z‖ ≤ normOne (coeff F) := by
  change ‖valueHom (normalized z) (normalized_bounded hr z) F‖ ≤ _
  rw [valueHom_apply]
  exact value_bound _ (normalized_bounded hr z) _

def diag (k : ℕ) (t : ℂ) : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal fun _ => t

def scalePoly (k : ℕ) (t : ℂ) : LocalKernel.Poly k →+* LocalKernel.Poly k :=
  (MvPolynomial.aeval (linearCoordinates (diag k t))).toRingHom

theorem scale_eval (t : ℂ) (x : Fin k → ℂ) (p : LocalKernel.Poly k) :
    MvPolynomial.eval x (scalePoly k t p) = MvPolynomial.eval (t • x) p := by
  change MvPolynomial.eval x (MvPolynomial.aeval _ _) = _
  rw [linear_chart_eval]
  have he : diag k t *ᵥ x = t • x := funext (Matrix.mulVec_diagonal _ _)
  rw [he]

theorem scale_degree (t : ℂ) (p : LocalKernel.Poly k) : (scalePoly k t p).totalDegree ≤ p.totalDegree :=
  linear_chart_totalDegree_le _ _

theorem scale_cancel {t : ℂ} (ht : t ≠ 0) (p : LocalKernel.Poly k) :
    scalePoly k t⁻¹ (scalePoly k t p) = p := by
  apply MvPolynomial.funext
  intro x
  simp [scale_eval,smul_smul,ht]

theorem inverse_size (σ : Radius) {L : ℕ} (p : LocalKernel.Poly k) (hd : p.totalDegree ≤ L) :
    coeffNorm (fun _ => 1) (scalePoly k (σ.val : ℂ)⁻¹ p) ≤
      σ.val⁻¹^L * coeffNorm (fun _ => 1) p := by
  apply linear_chart_degree_bound _ ((one_le_inv₀ σ.property.1).mpr σ.property.2) _ p hd
  intro i
  classical
  simp [diag,Matrix.diagonal_apply,apply_ite norm,Complex.norm_real,Real.norm_of_nonneg σ.property.1.le]

def factorialSq (p : LocalKernel.Poly k) : ℝ :=
  ∑ a ∈ p.support, (∏ i, ((a i).factorial : ℝ)) * ‖MvPolynomial.coeff a p‖^2

theorem factorialSq_eq_metric {L : ℕ} (p : Polys k L) :
    factorialSq p.val = factorialNormSq p := (factorialNormSq_eq_support p).symm

def columnFactorial (p : Fin s → LocalKernel.Poly k) : ℝ := Real.sqrt (∑ i, factorialSq (p i))

private theorem factorial_bound {L : ℕ} (p : LocalKernel.Poly k) (hd : p.totalDegree ≤ L) :
    factorialSq p ≤ (L.factorial : ℝ) * (coeffNorm (fun _ => 1) p)^2 := by
  classical
  have hw {a : Fin k →₀ ℕ} (ha : a ∈ p.support) : ∏ i, ((a i).factorial : ℝ) ≤ L.factorial := by
    have hd' : ∑ i, a i ≤ L := calc
      ∑ i, a i = a.sum (fun _ n => n) := by rw [Finsupp.sum_fintype]; simp
      _ ≤ L := (MvPolynomial.le_totalDegree ha).trans hd
    exact_mod_cast (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.prod_factorial_dvd_factorial_sum Finset.univ a)).trans
      (Nat.factorial_le hd')
  simp only [factorialSq,coeffNorm,ChartSubstitution.weight,one_pow,Finset.prod_const_one,mul_one]
  calc
    _ ≤ ∑ a ∈ p.support, (L.factorial : ℝ) * ‖MvPolynomial.coeff a p‖^2 :=
      Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right (hw ha) (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => norm_nonneg _)) (by positivity)

theorem scaled_column_factorial (σ : Radius) {L : ℕ} (p : Fin s → LocalKernel.Poly k)
    (hd : ∀ i, (p i).totalDegree ≤ L) :
    columnFactorial (scalePoly k (σ.val : ℂ)⁻¹ ∘ p) ≤
      Real.sqrt (L.factorial : ℝ) * σ.val⁻¹^L * polynomialColumnSize p := by
  let v i := scalePoly k (σ.val : ℂ)⁻¹ (p i)
  let a i := coeffNorm (fun _ => 1) (v i)
  have hv i := factorial_bound (v i) ((scale_degree _ _).trans (hd i))
  have ha i : 0 ≤ a i := coeffNorm_nonneg (fun _ => zero_le_one) _
  have hh : ∑ i, factorialSq (v i) ≤ L.factorial * (∑ i, a i)^2 := calc
    _ ≤ ∑ i, L.factorial * (a i)^2 := Finset.sum_le_sum fun i _ => hv i
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left
                  (Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => ha i)) (by positivity)
  have hsum : (∑ i, a i) ≤ σ.val⁻¹^L * polynomialColumnSize p := by
    unfold polynomialColumnSize
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => inverse_size σ (p i) (hd i)
  change Real.sqrt (∑ i, factorialSq (v i)) ≤ _
  rw [mul_assoc]
  refine (Real.sqrt_le_sqrt hh).trans ?_
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (Finset.sum_nonneg (fun i _ => ha i))]
  exact mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)

/-- A single choice of polynomial columns and linear coefficients for all
scaled Taylor realizations of the original holomorphic kernel inputs. -/
structure Frame (A : Matrix (Fin b) (Fin s) (LocalKernel.Poly k)) (σ r : Radius)
    (L N : ℕ) (K C : ℝ) where
  n : ℕ
  count : n ≤ N
  P : Matrix (Fin s) (Fin n) (LocalKernel.Poly k)
  kernel : A * P = 0
  degree : ∀ i a, (P i a).totalDegree ≤ L
  factorial : ∀ a, columnFactorial (fun i => P i a) ≤ K
  coordinates : Inputs (A.map (scalePoly k (σ.val : ℂ))) →ₗ[ℂ] (Fin n → Taylor k)
  bound : ∀ H, vectorSize (coordinates H) ≤ C * vectorSize H.val
  represents : ∀ H (z : Ball k (σ.val*r.val)) i,
    ∑ j, MvPolynomial.eval (fun t => z.val t) (P i j) *
      onBall (mul_pos σ.property.1 r.property.1) (coordinates H j) z =
      value (fun t => z.val t / (σ.val : ℂ)) (H.val i)

/-- The ordinary output-ball coefficient functions depend complex-linearly on H. -/
def Frame.functions {A : Matrix (Fin b) (Fin s) (LocalKernel.Poly k)} {σ r : Radius}
    {L N : ℕ} {K C : ℝ} (F : Frame A σ r L N K C) :
    Inputs (A.map (scalePoly k (σ.val : ℂ))) →ₗ[ℂ] (Fin F.n → Ball k (σ.val*r.val) → ℂ) :=
  LinearMap.pi fun j => (onBall (mul_pos σ.property.1 r.property.1)).comp
    ((LinearMap.proj j).comp F.coordinates)

/-- Simultaneous uniform bounds for each coefficient function, with their
sum bounded in terms of the original ball supremum using the Taylor estimate. -/
theorem Frame.uniform_bounds {A : Matrix (Fin b) (Fin s) (LocalKernel.Poly k)} {σ r : Radius}
    {L N : ℕ} {K C : ℝ} (F : Frame A σ r L N K C) (hC : 0 ≤ C)
    (H : Inputs (A.map (scalePoly k (σ.val : ℂ)))) (M : ℝ)
    (hH : vectorSize H.val ≤ s * (2:ℝ)^k * M) :
    ∃ B : Fin F.n → ℝ, (∀ j z, ‖F.functions H j z‖ ≤ B j) ∧
      ∑ j, B j ≤ C * (s * (2:ℝ)^k * M) :=
  ⟨fun j => normOne (coeff (F.coordinates H j)),fun _ z => onBall_bound (mul_pos σ.property.1 r.property.1) _ z,
    (F.bound H).trans (mul_le_mul_of_nonneg_left hH hC)⟩

theorem of_wiener {L N : ℕ} {C : ℝ} {r : Radius} (σ : Radius)
    (A : Matrix (Fin b) (Fin s) (LocalKernel.Poly k))
    (hf : HasFrame (A.map (scalePoly k (σ.val : ℂ))) L N C r) :
    Nonempty (Frame A σ r L N (Real.sqrt (L.factorial : ℝ) * σ.val⁻¹^L * C) C) := by
  obtain ⟨n,hn,P,hAP,hdeg,hcol,T,hT⟩ := hf
  let Q := P.map (scalePoly k (σ.val : ℂ)⁻¹)
  have hσ : (σ.val : ℂ) ≠ 0 := by exact_mod_cast σ.property.1.ne'
  have hker : A * Q = 0 := by
    have he := congrArg (fun M => M.map (scalePoly k (σ.val : ℂ)⁻¹)) hAP
    dsimp only at he
    rw [Matrix.map_mul,Matrix.map_zero _ (map_zero _)] at he
    have ha : (A.map (scalePoly k (σ.val : ℂ))).map (scalePoly k (σ.val : ℂ)⁻¹) = A :=
      Matrix.ext fun i j => scale_cancel hσ (A i j)
    rwa [ha] at he
  refine ⟨⟨n,hn,Q,hker,fun i j => (scale_degree _ _).trans (hdeg i j),?_,T,fun H => (hT H).1,?_⟩⟩
  · intro j
    exact (scaled_column_factorial σ (fun i => P i j) (fun i => hdeg i j)).trans
      (mul_le_mul_of_nonneg_left (hcol j) (mul_nonneg (Real.sqrt_nonneg _)
        (pow_nonneg (inv_nonneg.mpr σ.property.1.le) _)))
  · intro H z i
    let x := normalized z
    have hx := normalized_bounded (mul_pos σ.property.1 r.property.1) z
    let E := valueHom x hx
    have he := E.map_mulVec (P.map ((restrictHom k r).comp (ofPolynomial _))) (T H) i
    rw [(hT H).2] at he
    have hpoint : (fun t => (r.val : ℂ) * x t) = fun t => z.val t / (σ.val : ℂ) := by
      have hr : (r.val : ℂ) ≠ 0 := by exact_mod_cast r.property.1.ne'
      funext t
      simp only [x,normalized,Complex.ofReal_mul]
      field_simp
      ring
    have hrestrict (v : Taylor k) : E (restriction r v) = value (fun t => z.val t / (σ.val : ℂ)) v := by
      rw [show E (restriction r v) = _ from valueHom_apply x hx _,value,LocalKernel.evaluation_restriction,hpoint]
      rfl
    change E (restriction r (H.val i)) = _ at he
    rw [hrestrict] at he
    refine (Finset.sum_congr rfl (fun j _ => ?_)).trans he.symm
    change MvPolynomial.eval _ (scalePoly k (σ.val : ℂ)⁻¹ (P i j)) * E (T H j) =
      E (restriction r (ofPolynomial _ (P i j))) * E (T H j)
    rw [scale_eval,hrestrict,value_polynomial]
    simp [Pi.smul_def,smul_eq_mul,div_eq_inv_mul]

/-- Radius, degree, count, factorial bound, and coefficient bound all precede
the polynomial matrix, hence in particular every section in its kernel. -/
theorem uniform_of_claim (k m b s : ℕ) (h : UniformClaim k m b s) (σ : Radius) :
    ∃ L N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ r : Radius,
      ∀ A : Matrix (Fin b) (Fin s) (LocalKernel.Poly k), (∀ i j, (A i j).totalDegree ≤ m) →
        Nonempty (Frame A σ r L N (Real.sqrt (L.factorial : ℝ) * σ.val⁻¹^L * C) C) := by
  obtain ⟨L,N,C,hC,r,hh⟩ := h
  exact ⟨L,N,C,hC,r, fun A hA => of_wiener σ A
    (hh _ (fun i j => (scale_degree _ (A i j)).trans (hA i j)))⟩

/-- Ambient representative of the coefficient function on a ball of radius r. -/
def ballValue (r : ℝ) (F : Taylor k) (z : EuclideanSpace ℂ (Fin k)) : ℂ :=
  value (fun i => z i / (r : ℂ)) F

theorem ballValue_eq_onBall {r : ℝ} (hr : 0 < r) (F : Taylor k) (z : Ball k r) :
    ballValue r F z.val = onBall hr F z := (valueHom_apply _ (normalized_bounded hr z) F).symm

/-- Absolute Taylor sums are Fréchet holomorphic in the open Euclidean
ball. On each smaller ball the one-dimensional Cauchy estimate along every
complex line bounds the derivative by the same summable coefficient family. -/
theorem ballValue_differentiable {r : ℝ} (hr : 0 < r) (F : Taylor k) :
    DifferentiableOn ℂ (ballValue r F) (Metric.ball 0 r) := by
  intro x hx
  have hx' := mem_ball_zero_iff.mp hx
  obtain ⟨q,hqx,hqr⟩ := exists_between hx'
  have hd : 0 < r-q := sub_pos.mpr hqr
  let f (a : Fin k →₀ ℕ) (z : EuclideanSpace ℂ (Fin k)) :=
    coeff F a * ∏ i, (z i / (r : ℂ))^(a i)
  have hol (a) : Differentiable ℂ (f a) := by
    apply (differentiable_const _).mul
    suffices aux : ∀ S : Finset (Fin k), Differentiable ℂ
      (fun y : EuclideanSpace ℂ (Fin k) => ∏ i ∈ S, (y i / (r:ℂ))^(a i)) from aux _
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      simp only [Finset.prod_insert hi]
      have hi' : Differentiable ℂ (fun y : EuclideanSpace ℂ (Fin k) => y i / (r : ℂ)) := by
        simpa only [div_eq_mul_inv] using ((EuclideanSpace.proj i :
          EuclideanSpace ℂ (Fin k) →L[ℂ] ℂ).differentiable.mul (differentiable_const (r : ℂ)⁻¹))
      exact (hi'.pow _).mul ih
  have bound (a z) (hz : ‖z‖ ≤ r) : ‖f a z‖ ≤ ‖coeff F a‖ := by
    simp only [f,norm_mul,norm_prod,norm_pow]
    apply mul_le_of_le_one_right (norm_nonneg _)
    apply Finset.prod_le_one (fun _ _ => pow_nonneg (norm_nonneg _) _)
    intro i _
    apply pow_le_one₀ (norm_nonneg _)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (div_le_one hr).mpr ((PiLp.norm_apply_le z i).trans hz)
  have derivative (a y) (hy : y ∈ Metric.ball 0 q) :
      ‖fderiv ℂ (f a) y‖ ≤ ‖coeff F a‖ / (r-q) := by
    rw [← ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ)]
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg (norm_nonneg _) hd.le)
    intro v hv
    let g (t : ℂ) := f a (y + t • v)
    have hg : Differentiable ℂ g := (hol a).comp ((differentiable_const _).add (differentiable_id.smul_const v))
    have hg' : HasDerivAt g (fderiv ℂ (f a) y v) 0 := by
      let line (t : ℂ) := y + t • v
      have hl : HasDerivAt line v 0 := by
        simpa [line] using (((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y)
      exact ((show HasFDerivAt (f a) (fderiv ℂ (f a) y) (line 0) by
        simpa [line] using (hol a y).hasFDerivAt).comp_hasDerivAt 0 hl)
    have hm := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd hg.diffContOnCl
      (C := ‖coeff F a‖) (c := (0 : ℂ)) (fun t ht => bound a _ (by
        have hy' := mem_ball_zero_iff.mp hy
        have ht' : ‖t‖ = r-q := by simpa [Metric.mem_sphere,dist_zero_right] using ht
        exact (norm_add_le y (t • v)).trans (by rw [norm_smul,hv,ht',mul_one]; linarith)))
    exact hg'.deriv ▸ hm
  have hu := (abs_coeff F).div_const (r-q)
  have hs : Summable fun a => f a x := (evaluation_absolutely_summable F _
    (fun i => by
      change ‖x i / (r : ℂ)‖ ≤ 1
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le]
      exact (div_le_one hr).mpr ((PiLp.norm_apply_le x i).trans hx'.le))).of_norm
  exact (hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (fun a y _ => (hol a y).hasFDerivAt) derivative (mem_ball_zero_iff.mpr hqx) hs
    (mem_ball_zero_iff.mpr hqx)).differentiableAt.differentiableWithinAt

end AD470.BallFrame
