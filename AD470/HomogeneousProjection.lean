import AD470.GaussianMoments
import AD470.EntireCoefficients
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Simultaneous rotation and total-degree projection in the two-slot Gaussian space. -/

noncomputable section
open Complex MeasureTheory
open scoped BigOperators ENNReal
namespace AD470.HomogeneousProjection
open GaussianMoments

abbrev Coord (d : ℕ) := Fin d → ℂ
abbrev Pair (d : ℕ) := Coord d × Coord d
abbrev Angle := AddCircle (1 : ℝ)
abbrev angleMeasure : Measure Angle := AddCircle.haarAddCircle
abbrev productGaussian (d : ℕ) := (gaussian d).prod (gaussian d)

def phase (t : Angle) : ℂ := fourier 1 t
theorem norm_phase (t : Angle) : ‖phase t‖ = 1 := Circle.norm_coe _
theorem continuous_phase : Continuous phase := (fourier 1).continuous

private def scalarRotation (t : Angle) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := phase t * z
  invFun z := (phase t)⁻¹ * z
  left_inv z := inv_mul_cancel_left₀ (norm_ne_zero_iff.mp ((norm_phase t).trans_ne one_ne_zero)) z
  right_inv z := mul_inv_cancel_left₀ (norm_ne_zero_iff.mp ((norm_phase t).trans_ne one_ne_zero)) z
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := by simp [Complex.real_smul]; ring
  norm_map' z := by simp [norm_mul, norm_phase]

def rotate {d : ℕ} (t : Angle) (x : Pair d) : Pair d := ((phase t) • x.1, (phase t) • x.2)

theorem rotate_preserves_gaussian (d : ℕ) (t : Angle) :
    MeasurePreserving (fun x : Coord d => phase t • x) (gaussian d) (gaussian d) := by
  let R (x : Coord d) := phase t • x
  have hvol : MeasurePreserving R volume volume := volume_preserving_pi fun _ => (scalarRotation t).measurePreserving
  have he (x : Coord d) : density (R x) = density x := by
    apply Subtype.ext
    change (density (R x) : ℝ) = (density x : ℝ)
    rw [density_formula, density_formula]
    simp only [R, Pi.smul_apply, norm_smul, norm_phase, one_mul]
  refine ⟨hvol.measurable, ?_⟩
  ext S hS
  rw [Measure.map_apply hvol.measurable hS, gaussian, withDensity_apply _ (hvol.measurable hS),
    withDensity_apply _ hS]
  simpa only [he] using hvol.setLIntegral_comp_preimage hS (density_measurable d).coe_nnreal_ennreal

theorem rotate_preserves (d : ℕ) (t : Angle) :
    MeasurePreserving (rotate (d:=d) t) (productGaussian d) (productGaussian d) :=
  (rotate_preserves_gaussian d t).prod (rotate_preserves_gaussian d t)

def project {d : ℕ} (n : ℕ) (G : Pair d → ℂ) (x : Pair d) : ℂ :=
  fourierCoeff (fun t : Angle => G (rotate t x)) n

private theorem average_sq (f : Angle → ℂ) (hf : Measurable f) :
    ‖∫ t, f t ∂angleMeasure‖ₑ^2 ≤ ∫⁻ t, ‖f t‖ₑ^2 ∂angleMeasure := by
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq angleMeasure Real.HolderConjugate.two_two
    (f := fun _ => 1) (g := fun t => ‖f t‖ₑ) aemeasurable_const hf.enorm.aemeasurable
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, ENNReal.rpow_two, lintegral_const,
    measure_univ, mul_one] at hh
  simp only [one_pow, ENNReal.one_rpow, one_mul] at hh
  have h := pow_le_pow_left' ((enorm_integral_le_lintegral_enorm f).trans hh) 2
  convert h using 1
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- Total-degree Fourier projection is contractive in the actual product Gaussian squared norm. -/
theorem project_contractive {d : ℕ} (n : ℕ) (G : Pair d → ℂ) (hG : Measurable G) :
    (∫⁻ x, ‖project n G x‖ₑ^2 ∂productGaussian d) ≤ ∫⁻ x, ‖G x‖ₑ^2 ∂productGaussian d := by
  have hrot : Continuous (Function.uncurry (rotate (d:=d))) := by
    unfold Function.uncurry rotate
    exact ((continuous_phase.comp continuous_fst).smul (continuous_fst.comp continuous_snd)).prodMk
      ((continuous_phase.comp continuous_fst).smul (continuous_snd.comp continuous_snd))
  have hmeas : Measurable (fun p : Pair d × Angle => ‖G (rotate p.2 p.1)‖ₑ^2) :=
    ((hG.comp (hrot.measurable.comp measurable_swap)).enorm).pow_const 2
  have hpoint (x : Pair d) : ‖project n G x‖ₑ^2 ≤ ∫⁻ t, ‖G (rotate t x)‖ₑ^2 ∂angleMeasure := by
    have hf : Measurable (fun t : Angle => fourier (- (n:ℤ)) t * G (rotate t x)) := (fourier (- (n:ℤ)) (T:=1)).continuous.measurable.mul
      (hG.comp (hrot.measurable.comp (measurable_id.prodMk measurable_const)))
    have he (t : Angle) : ‖fourier (-(n:ℤ)) t‖ₑ = 1 := by rw [← ofReal_norm_eq_enorm, show ‖fourier (-(n:ℤ)) t‖ = 1 from Circle.norm_coe _, ENNReal.ofReal_one]
    simpa only [project, fourierCoeff, smul_eq_mul, enorm_mul, he, one_mul] using
      average_sq (fun t : Angle => fourier (-(n:ℤ)) t * G (rotate t x)) hf
  calc
    _ ≤ _ := lintegral_mono hpoint
    _ = ∫⁻ t : Angle, ∫⁻ x, ‖G (rotate t x)‖ₑ^2 ∂productGaussian d ∂angleMeasure :=
      lintegral_lintegral_swap hmeas.aemeasurable
    _ = _ := by
      simp_rw [(rotate_preserves d _).lintegral_comp (hG.enorm.pow_const 2)]
      simp

private theorem phase_pow (t : Angle) (m : ℕ) : phase t ^ m = fourier (m:ℤ) t := by
  induction m with
  | zero => simp [fourier_zero]
  | succ m ih => rw [pow_succ, ih, Nat.cast_succ, fourier_add]; rfl

private theorem integral_character (m : ℤ) :
    (∫ t : Angle, fourier m t ∂angleMeasure) = if m=0 then 1 else 0 := by
  split_ifs with h
  · subst m
    simp only [fourier_zero, integral_const, measureReal_univ_eq_one, one_smul]
  · exact integral_eq_zero_of_add_right_eq_neg (μ := angleMeasure) (fourier_add_half_inv_index h zero_lt_one)

def graded {d : ℕ} (f : Coord d → ℂ) (n k : ℕ) : Poly d :=
  if k ≤ n then EntireCoefficients.block f (n-k) else 0

theorem graded_correct {d : ℕ} (f : Coord d → ℂ) (n k : ℕ) : correctCoefficientGrade n k (graded f n k) := by
  by_cases hk : k ≤ n
  · exact Or.inr ⟨hk, by simpa [graded,hk] using EntireCoefficients.block_homogeneous f (n-k)⟩
  · exact Or.inl (by simp [graded,hk])

private theorem integral_series {d : ℕ} (f : Coord d → ℂ) (hf : Differentiable ℂ f)
    (x : Coord d) (n k : ℕ) :
    (∫ t : Angle, fourier (-(n:ℤ)) t * (phase t ^ k * f (phase t • x)) ∂angleMeasure) =
      MvPolynomial.eval x (graded f n k) := by
  classical
  letI : Countable (BallTaylor.Multi d) := Finsupp.equivFunOnFinite.injective.countable
  let deg (a : BallTaylor.Multi d) := ∑ i, a i
  let b (a : BallTaylor.Multi d) := EntireCoefficients.coefficient f a * ∏ i, x i^a i
  let char (a : BallTaylor.Multi d) (t : Angle) := fourier (-(n:ℤ)+(k:ℤ)+(deg a:ℤ)) t
  let T (a : BallTaylor.Multi d) (t : Angle) := char a t * b a
  let r := ‖x‖+1
  have hr : 0 < r := by dsimp [r]; positivity
  let B (a : BallTaylor.Multi d) := ‖EntireCoefficients.coefficient f a‖ * r^(deg a)
  have hB : Summable B := EntireCoefficients.summable_on_radius f hf hr
  have hb (a : BallTaylor.Multi d) : ‖b a‖ ≤ B a := by
    simp only [b,B,deg,norm_mul,norm_prod,norm_pow,← Finset.prod_pow_eq_pow_sum]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Finset.prod_le_prod (fun i _ => pow_nonneg (norm_nonneg _) _)
    intro i _
    apply pow_le_pow_left₀ (norm_nonneg _)
    have h := norm_le_pi_norm x i
    dsimp [r]
    linarith
  have hpoint (t : Angle) : HasSum (fun a => T a t)
      (fourier (-(n:ℤ)) t * (phase t ^ k * f (phase t • x))) := by
    apply (((EntireCoefficients.expansion f hf (phase t • x)).mul_left (phase t ^ k)).mul_left
      (fourier (-(n:ℤ)) t)).congr_fun
    intro a
    simp only [T,char,b,deg,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, fourier_add, ← phase_pow]
    ring
  have hint : HasSum (fun a => ∫ t, T a t ∂angleMeasure)
      (∫ t : Angle, fourier (-(n:ℤ)) t * (phase t ^ k * f (phase t • x)) ∂angleMeasure) :=
    hasSum_integral_of_dominated_convergence (fun a _ => B a)
      (fun a => ((fourier _).continuous.mul continuous_const).aestronglyMeasurable)
      (fun a => Filter.Eventually.of_forall fun t => by
        change ‖char a t * b a‖ ≤ B a
        simpa only [norm_mul, show ‖char a t‖ = 1 from Circle.norm_coe _, one_mul] using hb a)
      (Filter.Eventually.of_forall fun _ => hB) (integrable_const _) (Filter.Eventually.of_forall hpoint)
  have hintTerm (a : BallTaylor.Multi d) : (∫ t, T a t ∂angleMeasure) =
      if deg a+k=n then b a else 0 := by
    unfold T char
    rw [integral_mul_const, integral_character]
    by_cases h : deg a+k=n
    · simp [h, show -(n:ℤ)+(k:ℤ)+(deg a:ℤ)=0 by omega]
    · simp [h, show -(n:ℤ)+(k:ℤ)+(deg a:ℤ)≠0 by omega]
  simp_rw [hintTerm] at hint
  rw [← hint.tsum_eq]
  by_cases hd : k ≤ n
  · let S := Finset.finsuppAntidiag (Finset.univ : Finset (Fin d)) (n-k)
    rw [tsum_eq_sum (s:=S) (fun a ha => if_neg (by
      intro he
      apply ha
      exact Finset.mem_finsuppAntidiag.mpr ⟨by change deg a = n-k; omega, Finset.subset_univ _⟩))]
    simp only [graded, if_pos hd, EntireCoefficients.block, map_sum, MvPolynomial.eval_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    apply Finset.sum_congr rfl
    intro a ha
    have h : deg a = n-k := (Finset.mem_finsuppAntidiag.mp ha).1
    rw [if_pos (by omega)]
  · simp [graded,hd,show ∀ a, deg a+k ≠ n from fun _ => by omega]

theorem eval_homogeneous {d n : ℕ} (p : Poly d) (hp : p.IsHomogeneous n) (x : Coord d) (u : ℂ) :
    MvPolynomial.eval (u • x) p = u^n * MvPolynomial.eval x p := by
  simp only [MvPolynomial.eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hdeg : a.degree = n := by
    by_contra hn
    exact (MvPolynomial.mem_support_iff.mp ha) (hp.coeff_eq_zero hn)
  have hd : ∑ i, a i = n := (Finsupp.sum_fintype a (fun _ m => m) (fun _ => rfl)).symm.trans hdeg
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,hd]
  ring

/-- The entire two-slot lift in the fixed original generators. -/
def entireJet {d s : ℕ} (p : Fin s → Poly d) (c : Fin s → Coord d → ℂ) (x : Pair d) : ℂ :=
  ∑ i, MvPolynomial.eval (x.1+x.2) (p i) * c i x.1

theorem continuous_entireJet {d s : ℕ} (p : Fin s → Poly d) (c : Fin s → Coord d → ℂ)
    (hc : ∀ i, Continuous (c i)) : Continuous (entireJet p c) := by
  apply continuous_finset_sum
  intro i _
  exact ((p i).continuous_eval.comp (continuous_fst.add continuous_snd)).mul ((hc i).comp continuous_fst)

/-- The degree-n projection is the polynomial jet of the degree-(n-dᵢ)
    pieces of the entire scalar functions, including all negative-degree cases. -/
theorem project_jet {d s : ℕ} (p : Fin s → Poly d) (k : Fin s → ℕ)
    (hp : ∀ i, (p i).IsHomogeneous (k i)) (c : Fin s → Coord d → ℂ)
    (hc : ∀ i, Differentiable ℂ (c i)) (n : ℕ) (x : Pair d) :
    project n (entireJet p c) x = jointValue (jet p (fun i => graded (c i) n (k i))) x.1 x.2 := by
  let T (i : Fin s) (t : Angle) := fourier (-(n:ℤ)) t * (phase t^(k i) * c i (phase t • x.1))
  let a (i : Fin s) := MvPolynomial.eval (x.1+x.2) (p i)
  have hcont (i : Fin s) : Continuous (fun t => a i * T i t) :=
    continuous_const.mul ((fourier _).continuous.mul ((continuous_phase.pow _).mul
      ((hc i).continuous.comp (continuous_phase.smul continuous_const))))
  have hF (t : Angle) : fourier (-(n:ℤ)) t * entireJet p c (rotate t x) = ∑ i, a i * T i t := by
    simp only [entireJet, rotate, ← smul_add, eval_homogeneous _ (hp _) _ _, Finset.mul_sum, a, T]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change (∫ t : Angle, fourier (-(n:ℤ)) t * entireJet p c (rotate t x) ∂angleMeasure) = _
  simp_rw [hF, integral_finset_sum _ (fun i _ => (hcont i).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)), integral_const_mul]
  rw [jet_value]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (a i * ·) (integral_series (c i) (hc i) x.1 n (k i))

private theorem degree_n_vacuum {d n : ℕ} (F : Poly d) (hF : F.IsHomogeneous n) (G : Pair d → ℂ)
    (hG : ∀ z, G (z,0) = MvPolynomial.eval z F) (z : Coord d) :
    project n G (z,0) = MvPolynomial.eval z F := by
  change (∫ t : Angle, fourier (-(n:ℤ)) t * G (rotate t (z,0)) ∂angleMeasure) = _
  have he (t : Angle) : fourier (-(n:ℤ)) t * G (rotate t (z,0)) = MvPolynomial.eval z F := by
    simp only [rotate,smul_zero,hG,eval_homogeneous F hF,phase_pow,← mul_assoc,← fourier_add,
      neg_add_cancel,fourier_zero,one_mul]
  simp only [he, integral_const, measureReal_univ_eq_one, one_smul]

theorem reconstruct {d s : ℕ} (p : Fin s → Poly d) (k : Fin s → ℕ)
    (hp : ∀ i, (p i).IsHomogeneous (k i)) (c : Fin s → Coord d → ℂ)
    (hc : ∀ i, Differentiable ℂ (c i)) (n : ℕ) (F : Poly d) (hF : F.IsHomogeneous n)
    (hsolve : ∀ z, entireJet p c (z,0) = MvPolynomial.eval z F) :
    (∑ i, p i * graded (c i) n (k i)) = F := by
  apply MvPolynomial.funext
  intro z
  have he := (project_jet p k hp c hc n (z,0)).symm.trans (degree_n_vacuum F hF _ hsolve z)
  simpa only [jet_value,add_zero,map_sum,map_mul] using he

private theorem energy_eq {d : ℕ} (G : Pair d → ℂ)
    (hG : Integrable (fun x => Complex.normSq (G x)) (productGaussian d)) :
    ENNReal.ofReal (∫ x, Complex.normSq (G x) ∂productGaussian d) =
      ∫⁻ x, ‖G x‖ₑ^2 ∂productGaussian d := by
  rw [ofReal_integral_eq_lintegral_ofReal hG (Filter.Eventually.of_forall fun _ => Complex.normSq_nonneg _)]
  simp only [Complex.normSq_eq_norm_sq,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm]

/-- Projection of the given actual L² entire lift, with the Gaussian squared
    norm at most that of the full lift. -/
theorem project_jet_bound {d s : ℕ} (p : Fin s → Poly d) (k : Fin s → ℕ)
    (hp : ∀ i, (p i).IsHomogeneous (k i)) (c : Fin s → Coord d → ℂ)
    (hc : ∀ i, Differentiable ℂ (c i)) (n : ℕ)
    (hG : Integrable (fun x => Complex.normSq (entireJet p c x)) (productGaussian d)) :
    jointSq (jet p (fun i => graded (c i) n (k i))) ≤
      ∫ x, Complex.normSq (entireJet p c x) ∂productGaussian d := by
  let j := jet p (fun i => graded (c i) n (k i))
  have h := project_contractive n (entireJet p c) (continuous_entireJet p c (fun i => (hc i).continuous)).measurable
  simp_rw [project_jet p k hp c hc n] at h
  change (∫⁻ x : Pair d, ‖jointValue j x.1 x.2‖ₑ^2 ∂productGaussian d) ≤ _ at h
  rw [← energy_eq _ (joint_integrable j), ← energy_eq _ hG, joint_integral] at h
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => Complex.normSq_nonneg _)).mp h

/-- For any homogeneous generator family, a single entire weighted lift
    yields all required grade-n polynomial coefficients under its actual norm hypothesis. -/
theorem polynomial_lift_of_entire {d s : ℕ} (p : Fin s → Poly d) (k : Fin s → ℕ)
    (hp : ∀ i, (p i).IsHomogeneous (k i)) (c : Fin s → Coord d → ℂ)
    (hc : ∀ i, Differentiable ℂ (c i)) (n : ℕ) (F : Poly d) (hF : F.IsHomogeneous n)
    (hsolve : ∀ z, entireJet p c (z,0) = MvPolynomial.eval z F)
    (hG : Integrable (fun x => Complex.normSq (entireJet p c x)) (productGaussian d))
    (B : ℝ) (hbound : (∫ x, Complex.normSq (entireJet p c x) ∂productGaussian d) ≤ B * fockSq F) :
    ∃ h : Fin s → Poly d, (∀ i, correctCoefficientGrade n (k i) (h i)) ∧
      (∑ i, p i * h i) = F ∧ jointSq (jet p h) ≤ B * fockSq F :=
  ⟨_, fun i => graded_correct (c i) n (k i), reconstruct p k hp c hc n F hF hsolve,
    (project_jet_bound p k hp c hc n hG).trans hbound⟩

end AD470.HomogeneousProjection
