import AD470.SelectedResidual
import AD470.LocalKernel

/-! Returning smaller Taylor disks and their polynomial frames to the original chart. -/

noncomputable section
open scoped BigOperators Matrix
namespace AD470.ReturnChart
open ChartPullback ChartSubstitution ChosenCoordinates NodeChart PowerSeriesWiener
open SelectedResidual SelectedSymbols WienerConvolution WienerMatrix WienerRing WienerSubstitution
open LocalKernel (Radius Taylor restriction restrictHom)

variable {k : ℕ} {z : Fin (k+1) → ℂ}

def lowerScale (ρ : ℝ) : ℝ := min (1/3) ρ

theorem lowerScale_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < lowerScale ρ :=
  lt_min (by norm_num) hρ

/-- One isotropic output disk for every allowed longitudinal circle. -/
def outputRadius {ρ : ℝ} (hρ : 0 < ρ) (r : Radius) : Radius :=
  ⟨(lowerScale ρ / 2)*r.val, mul_pos (half_pos (lowerScale_pos hρ)) r.property.1, by
    have hl : lowerScale ρ ≤ 1/3 := min_le_left _ _
    exact (mul_le_of_le_one_right (half_pos (lowerScale_pos hρ)).le r.property.2).trans (by linarith)⟩

private theorem scales_norm {R ρ : ℝ} (hR : 1/3 ≤ R) (hρ : 0 < ρ) (i : Fin (k+1)) :
    lowerScale ρ ≤ ‖scales k R ρ i‖ := by
  have hR' : 0 ≤ R := by linarith
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [lowerScale,scales,Complex.norm_real,Real.norm_of_nonneg hR'] using
      (min_le_left (1/3 : ℝ) ρ).trans hR
  · simp [lowerScale,scales,Complex.norm_real,Real.norm_of_nonneg hρ.le]

/-- The inverse of the entire forward coordinate matrix, including the radii. -/
def inverseMatrix (c : Chart z) (R ρ : ℝ) : Matrix (Fin (k+1)) (Fin (k+1)) ℂ :=
  Matrix.diagonal (fun i => (scales k R ρ i)⁻¹) * c.inverse

private theorem inverse_row (c : Chart z) {R ρ : ℝ} (hR : 1/3 ≤ R) (hρ : 0 < ρ) (i : Fin (k+1)) :
    (∑ j, ‖inverseMatrix c R ρ i j‖) ≤ 2 / lowerScale ρ := by
  have hs := scales_norm (k := k) hR hρ i
  simp only [inverseMatrix,Matrix.diagonal_mul,norm_mul,norm_inv,← Finset.mul_sum]
  calc
    _ ≤ (lowerScale ρ)⁻¹ * 2 :=
      mul_le_mul (inv_anti₀ (lowerScale_pos hρ) hs) (c.inverse_row i)
        (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (inv_nonneg.mpr (lowerScale_pos hρ).le)
    _ = _ := by ring

def inversePoly (c : Chart z) (R ρ : ℝ) :
    CylinderInverse.Poly k →+* CylinderInverse.Poly k :=
  (MvPolynomial.aeval (linearCoordinates (inverseMatrix c R ρ))).toRingHom

theorem inverse_degree (c : Chart z) (R ρ : ℝ) (p : CylinderInverse.Poly k) :
    (inversePoly c R ρ p).totalDegree ≤ p.totalDegree :=
  linear_chart_totalDegree_le _ _

theorem inverse_coeffNorm (c : Chart z) {R ρ : ℝ} (hR : 1/3 ≤ R) (hρ : 0 < ρ)
    {d : ℕ} (p : CylinderInverse.Poly k) (hd : p.totalDegree ≤ d) :
    coeffNorm (fun _ => 1) (inversePoly c R ρ p) ≤
      (max 1 (2 / lowerScale ρ))^d * coeffNorm (fun _ => 1) p :=
  linear_chart_degree_bound _ (le_max_left ..)
    (fun i => (inverse_row c hR hρ i).trans (le_max_right ..)) p hd

theorem inverse_columnSize {s : ℕ} (c : Chart z) {R ρ : ℝ} (hR : 1/3 ≤ R) (hρ : 0 < ρ)
    {d : ℕ} (p : Fin s → CylinderInverse.Poly k) (hd : ∀ i, (p i).totalDegree ≤ d) :
    LocalKernel.polynomialColumnSize (inversePoly c R ρ ∘ p) ≤
      (max 1 (2 / lowerScale ρ))^d * LocalKernel.polynomialColumnSize p := by
  unfold LocalKernel.polynomialColumnSize
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => inverse_coeffNorm c hR hρ (p i) (hd i)

def returningMatrix (c : Chart z) (R ρ : ℝ) :=
  ((lowerScale ρ / 2 : ℝ) : ℂ) • inverseMatrix c R ρ

private theorem returning_bound (c : Chart z) {R ρ : ℝ} (hR : 1/3 ≤ R) (hρ : 0 < ρ)
    (i : Fin (k+1)) : coeffNorm (fun _ => 1) (linearCoordinates (returningMatrix c R ρ) i) ≤ 1 := by
  refine (linear_coordinate_bound (fun _ => zero_le_one) _ i).trans ?_
  simp only [returningMatrix,Matrix.smul_apply, smul_eq_mul,norm_mul,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (half_pos (lowerScale_pos hρ)).le,← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (inverse_row c hR hρ i) (half_pos (lowerScale_pos hρ)).le).trans_eq ?_
  field_simp [(lowerScale_pos hρ).ne']

/-- Contractive return on complex Taylor coefficients already normalized at the induction radius. -/
def returnHom (c : Chart z) {R ρ : ℝ} (hR : 1/3 ≤ R) (hρ : 0 < ρ) :
    Taylor (k+1) →+* Taylor (k+1) :=
  hom (linearCoordinates (returningMatrix c R ρ)) (returning_bound c hR hρ)

theorem return_contractive (c : Chart z) {R ρ : ℝ} (hR : 1/3 ≤ R) (hρ : 0 < ρ) (H : Taylor (k+1)) :
    size (returnHom c hR hρ H) ≤ size H := hom_contractive _ _ _

def dilatePoly {n : ℕ} (r : Radius) : LocalKernel.Poly n →+* LocalKernel.Poly n :=
  (MvPolynomial.aeval (fun i => MvPolynomial.C (r.val : ℂ) * MvPolynomial.X i)).toRingHom

private theorem restrict_monomial {n : ℕ} (r : Radius) (a : Fin n →₀ ℕ) (v : ℂ) :
    restrictHom n r (ofPolynomial _ (MvPolynomial.monomial a v)) =
      ofPolynomial _ (MvPolynomial.monomial a ((r.val : ℂ)^(∑ i, a i)*v)) := by
  classical
  apply WienerRing.ext
  intro b
  change (r.val : ℂ)^(∑ i, b i)*MvPolynomial.coeff b (MvPolynomial.monomial a v) = _
  change _ = MvPolynomial.coeff b (MvPolynomial.monomial a _)
  by_cases hb : a=b <;> simp [MvPolynomial.coeff_monomial,hb]

theorem restrict_polynomial {n : ℕ} (r : Radius) (p : LocalKernel.Poly n) :
    restrictHom n r (ofPolynomial _ p) = ofPolynomial _ (dilatePoly r p) := by
  suffices he : (restrictHom n r).comp (ofPolynomial _) = (ofPolynomial _).comp (dilatePoly r) from
    DFunLike.congr_fun he p
  apply MvPolynomial.ringHom_ext
  · intro v
    simp only [RingHom.comp_apply,dilatePoly,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.aeval_C]
    simpa only [Finsupp.zero_apply,Finset.sum_const_zero,pow_zero,one_mul] using
      restrict_monomial (n := n) r 0 v
  · intro i
    change restrictHom n r (ofPolynomial _ (MvPolynomial.monomial (Finsupp.single i 1) 1)) =
      ofPolynomial _ (MvPolynomial.aeval _ (MvPolynomial.X i))
    rw [MvPolynomial.aeval_X,MvPolynomial.C_mul_X_eq_monomial,restrict_monomial]
    simp [Finsupp.single_apply]

theorem restrict_contractive {n : ℕ} (r : Radius) (H : Taylor n) :
    size (restrictHom n r H) ≤ size H := by
  apply (abs_coeff _).tsum_le_tsum _ (abs_coeff H)
  intro a
  change ‖(r.val : ℂ)^(∑ i, a i) * coeff H a‖ ≤ _
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg r.property.1.le]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ r.property.1.le r.property.2)

private theorem eval_sub {n : ℕ} (x : Fin n → ℂ) (f : Fin n → LocalKernel.Poly n) (p : LocalKernel.Poly n) :
    MvPolynomial.eval x (MvPolynomial.aeval f p) = MvPolynomial.eval (fun i => MvPolynomial.eval x (f i)) p :=
  MvPolynomial.aeval_bind₁ x f p

private theorem eval_dilate {n : ℕ} (x : Fin n → ℂ) (r : Radius) (p : LocalKernel.Poly n) :
    MvPolynomial.eval x (dilatePoly r p) = MvPolynomial.eval ((r.val : ℂ) • x) p := by
  change MvPolynomial.eval x (MvPolynomial.aeval _ p) = _
  rw [eval_sub]
  simp [Pi.smul_def,smul_eq_mul]

private theorem eval_scaled (c : Chart z) (R ρ : ℝ) (x : Fin (k+1) → ℂ) (p : CylinderInverse.Poly k) :
    MvPolynomial.eval x (scaledPolynomial c R ρ p) =
      MvPolynomial.eval (c.forward *ᵥ (fun i => scales k R ρ i * x i)) p := by
  change MvPolynomial.eval x (MvPolynomial.aeval _ (MvPolynomial.aeval (linearCoordinates c.forward) p)) = _
  rw [eval_sub, linear_chart_eval]
  simp

theorem inverse_scaled (c : Chart z) {R ρ : ℝ} (hR : 1/3 ≤ R) (hρ : 0 < ρ) (p : CylinderInverse.Poly k) :
    inversePoly c R ρ (scaledPolynomial c R ρ p) = p := by
  apply MvPolynomial.funext
  intro x
  change MvPolynomial.eval x (MvPolynomial.aeval _ _) = _
  rw [linear_chart_eval,eval_scaled]
  have hv : (fun i => scales k R ρ i * ((inverseMatrix c R ρ) *ᵥ x) i) = c.inverse *ᵥ x := by
    funext i
    have hn := norm_pos_iff.mp ((lowerScale_pos hρ).trans_le (scales_norm (k := k) hR hρ i))
    simp [inverseMatrix,← Matrix.mulVec_mulVec,Matrix.mulVec_diagonal,← mul_assoc,hn]
  rw [hv,Matrix.mulVec_mulVec,c.forward_inverse,Matrix.one_mulVec]

theorem return_polynomial (c : Chart z) {R ρ : ℝ} (hR : 1/3 ≤ R) (hρ : 0 < ρ)
    (r : Radius) (p : CylinderInverse.Poly k) :
    returnHom c hR hρ (restrictHom _ r (ofPolynomial _ p)) =
      restrictHom _ (outputRadius hρ r) (ofPolynomial _ (inversePoly c R ρ p)) := by
  rw [restrict_polynomial,restrict_polynomial,returnHom,hom_polynomial]
  apply congrArg (ofPolynomial _)
  apply MvPolynomial.funext
  intro x
  change MvPolynomial.eval x (MvPolynomial.aeval _ _) = _
  rw [linear_chart_eval,eval_dilate,eval_dilate]
  change _ = MvPolynomial.eval _ (MvPolynomial.aeval _ p)
  rw [linear_chart_eval]
  congr 1
  rw [returningMatrix,Matrix.smul_mulVec_assoc,Matrix.mulVec_smul,smul_smul]
  congr 1
  simp [outputRadius,mul_comm]

theorem round_trip (c : Chart z) {R ρ : ℝ} (fit : Fits R ρ) (hR : 1/3 ≤ R) (hρ : 0 < ρ)
    (r : Radius) (H : Taylor (k+1)) :
    returnHom c hR hρ (restrictHom _ r (pull c fit H)) = restriction (outputRadius hρ r) H := by
  let T := (returnHom c hR hρ).comp ((restrictHom _ r).comp (pull c fit))
  have he : T = restrictHom _ (outputRadius hρ r) := by
    apply contractive_ext
    · intro x
      exact (return_contractive c hR hρ _).trans ((restrict_contractive r _).trans (pull_contractive c fit x))
    · exact restrict_contractive _
    · intro p
      change returnHom c hR hρ (restrictHom _ r (pull c fit (ofPolynomial _ p))) = _
      rw [pull_polynomial]
      change returnHom c hR hρ (restrictHom _ r (ofPolynomial _ (scaledPolynomial c R ρ p))) = _
      rw [return_polynomial,inverse_scaled c hR hρ]
  exact DFunLike.congr_fun he H

/-- The same return acts complex-linearly on normalized scalar coefficients. -/
def returnLinear (c : Chart z) {R ρ : ℝ} (hR : 1/3 ≤ R) (hρ : 0 < ρ) :
    Taylor (k+1) →ₗ[ℂ] Taylor (k+1) where
  toFun := returnHom c hR hρ
  map_add' := map_add _
  map_smul' a H := by
    simp only [Algebra.smul_def,map_mul,RingHom.id_apply]
    congr 1
    change hom _ _ (ofPolynomial _ (MvPolynomial.C a)) = ofPolynomial _ (MvPolynomial.C a)
    simp only [hom_polynomial,MvPolynomial.aeval_C]
    rfl

/-- Polynomial columns for the scaled matrix pull back to polynomial kernel
columns for the original matrix. -/
theorem return_kernel {b s n : ℕ} (c : Chart z) {R ρ : ℝ} (hR : 1/3 ≤ R) (hρ : 0 < ρ)
    (A : Matrix (Fin b) (Fin s) (CylinderInverse.Poly k))
    (Q : Matrix (Fin s) (Fin n) (CylinderInverse.Poly k))
    (hQ : A.map (scaledPolynomial c R ρ) * Q = 0) :
    A * Q.map (inversePoly c R ρ) = 0 := by
  have he := congrArg (fun M => M.map (inversePoly c R ρ)) hQ
  dsimp only at he
  rw [Matrix.map_mul,Matrix.map_zero _ (map_zero _)] at he
  have hc : (A.map (scaledPolynomial c R ρ)).map (inversePoly c R ρ) = A :=
    Matrix.ext fun i j => inverse_scaled c hR hρ (A i j)
  exact (congrArg (fun M => M * Q.map (inversePoly c R ρ)) hc.symm).trans he

/-- Return both sides of a reconstructed Taylor vector equation to the same
original polydisk. The coefficient vector passes through a contraction. -/
theorem return_representation {s n : ℕ} (c : Chart z) {R ρ : ℝ} (fit : Fits R ρ)
    (hR : 1/3 ≤ R) (hρ : 0 < ρ) (r : Radius)
    (Q : Matrix (Fin s) (Fin n) (CylinderInverse.Poly k))
    (y : Fin n → Taylor (k+1)) (H : Fin s → Taylor (k+1))
    (he : (Q.map ((restrictHom _ r).comp (ofPolynomial _))).mulVec y =
      restrictHom _ r ∘ pull c fit ∘ H) :
    ((Q.map (inversePoly c R ρ)).map ((restrictHom _ (outputRadius hρ r)).comp (ofPolynomial _))).mulVec
        (returnHom c hR hρ ∘ y) = restriction (outputRadius hρ r) ∘ H ∧
    LocalKernel.vectorSize (returnHom c hR hρ ∘ y) ≤ LocalKernel.vectorSize y := by
  constructor
  · funext i
    have hm := (returnHom c hR hρ).map_mulVec (Q.map ((restrictHom _ r).comp (ofPolynomial _))) y i
    have hmatrix : (Q.map ((restrictHom _ r).comp (ofPolynomial _))).map (returnHom c hR hρ) =
        (Q.map (inversePoly c R ρ)).map ((restrictHom _ (outputRadius hρ r)).comp (ofPolynomial _)) :=
      Matrix.ext fun t j => return_polynomial c hR hρ r (Q t j)
    rw [he,hmatrix] at hm
    exact hm.symm.trans (round_trip c fit hR hρ r (H i))
  · exact Finset.sum_le_sum fun i _ => return_contractive c hR hρ (y i)

end AD470.ReturnChart
