import AD470.GaussianMoments
import AD470.SelectedCylinder
import AD470.RationalKernelIdentity
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Nat.Factorial.BigOperators

/-! Center transport of fixed-degree factorial-normed polynomial jets. -/

noncomputable section
open scoped BigOperators
open MvPolynomial
namespace AD470.JetTransport

open ChartSubstitution
variable {n L : ℕ}

/-- Finite-dimensional Gaussian norm of the jet polynomial. -/
def jetNorm (p : Poly n) : ℝ := Real.sqrt (fockSq p)

theorem gaussian_jetNorm (p : Poly n) :
    jetNorm p = Real.sqrt (∫ z, Complex.normSq (eval z p) ∂GaussianMoments.gaussian n) := by
  rw [GaussianMoments.fock_integral, jetNorm]

/-- Translation in all variables at once. -/
def translate (v : Fin n → ℂ) : Poly n →ₐ[ℂ] Poly n :=
  aeval fun i => C (v i) + X i

theorem translate_affine (v : Fin n → ℂ) : translate v = RationalKernelIdentity.affineSub v 1 := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [translate,RationalKernelIdentity.affineSub]

theorem eval_translate (v z : Fin n → ℂ) (p : Poly n) :
    eval z (translate v p) = eval (v+z) p := by
  change aeval z (bind₁ _ p) = _
  rw [aeval_bind₁]
  simp only [map_add,aeval_C,aeval_X]
  rfl

theorem translate_translate (a b : Fin n → ℂ) (p : Poly n) :
    translate a (translate b p) = translate (b+a) p := by
  apply MvPolynomial.funext
  intro z
  simp [eval_translate,add_assoc]

theorem translate_degree (v : Fin n → ℂ) (p : Poly n) :
    (translate v p).totalDegree ≤ p.totalDegree := by
  have hc (i : Fin n) : (C (v i) + X i : Poly n).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (by simp)
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro a ha
  change (aeval (fun i => C (v i) + X i : Fin n → Poly n) (MvPolynomial.monomial a _)).totalDegree ≤ _
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  refine (totalDegree_mul _ _).trans ?_
  change (C _).totalDegree + _ ≤ _
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans ?_
  calc
    _ ≤ ∑ i, a i := Finset.sum_le_sum fun i _ =>
      (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (a i) (hc i))
    _ ≤ _ := by
      have h := le_totalDegree ha
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h

theorem jetNorm_le_coeffNorm (p : Poly n) (hd : p.totalDegree ≤ L) :
    jetNorm p ≤ Real.sqrt (L.factorial : ℝ) * coeffNorm (fun _ => 1) p := by
  classical
  have dh {a : Fin n →₀ ℕ} (ha : a ∈ p.support) : ∑ i, a i ≤ L := by
    have h := (le_totalDegree ha).trans hd
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  have hw {a : Fin n →₀ ℕ} (ha : a ∈ p.support) : factorialWeight a ≤ L.factorial := by
    unfold factorialWeight
    exact_mod_cast (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.prod_factorial_dvd_factorial_sum Finset.univ a)).trans
      (Nat.factorial_le (dh ha))
  have hs : fockSq p ≤ (L.factorial : ℝ) * (coeffNorm (fun _ => 1) p)^2 := by
    simp only [fockSq,Complex.normSq_eq_norm_sq,coeffNorm,ChartSubstitution.weight,one_pow,
      Finset.prod_const_one,mul_one]
    calc
      _ ≤ ∑ a ∈ p.support, (L.factorial : ℝ) * ‖p.coeff a‖^2 :=
        Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right (hw ha) (sq_nonneg _)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => norm_nonneg _)) (by positivity)
  exact (Real.sqrt_le_sqrt hs).trans_eq (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq
    (coeffNorm_nonneg (fun _ => zero_le_one) _) ])

theorem coeffNorm_le_jetNorm (p : Poly n) (hd : p.totalDegree ≤ L) :
    coeffNorm (fun _ => 1) p ≤ (((L+1)^n : ℕ) : ℝ) * jetNorm p := by
  classical
  have hcoeff (a : Fin n →₀ ℕ) (ha : a ∈ p.support) : ‖p.coeff a‖ ≤ jetNorm p := by
    have hw : (1:ℝ) ≤ factorialWeight a := by
      unfold factorialWeight
      exact_mod_cast show 1 ≤ ∏ i, (a i).factorial from Finset.prod_pos (fun i _ => Nat.factorial_pos _)
    have h := Finset.single_le_sum (s := p.support) (f := fun a => factorialWeight a * Complex.normSq (p.coeff a))
      (fun i _ => mul_nonneg (factorialWeight_nonneg _) (Complex.normSq_nonneg _)) ha
    have hh := (le_mul_of_one_le_left (Complex.normSq_nonneg _) hw).trans h
    rw [Complex.normSq_eq_norm_sq] at hh
    exact (Real.sqrt_sq (norm_nonneg (p.coeff a))).symm.le.trans (Real.sqrt_le_sqrt hh)
  have hcard := SelectedCylinder.support_card_le (⟨p,(mem_restrictTotalDegree _ _ _).mpr hd⟩ :
    SimplexSampling.Polys n L)
  calc
    _ = ∑ a ∈ p.support, ‖p.coeff a‖ := by simp [coeffNorm,ChartSubstitution.weight]
    _ ≤ ∑ _a ∈ p.support, jetNorm p := Finset.sum_le_sum hcoeff
    _ ≤ _ := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.sqrt_nonneg _)

def transportConstant (n L : ℕ) : ℝ := Real.sqrt (L.factorial : ℝ) * (((L+1)^n : ℕ) : ℝ)

/-- A polynomial growth bound, uniform over the full bounded-degree space. -/
theorem translate_bound {u : ℝ} (hu : 0 ≤ u) (v : Fin n → ℂ) (hv : ∀ i, ‖v i‖ ≤ u)
    (p : Poly n) (hd : p.totalDegree ≤ L) :
    jetNorm (translate v p) ≤ transportConstant n L * (1+u)^L * jetNorm p := by
  have hf i : coeffNorm (fun _ => 1) (C (v i) + X i : Poly n) ≤ 1+u := by
    refine (coeffNorm_add_le (fun _ => zero_le_one) _ _).trans ?_
    simp only [coeffNorm_C,coeffNorm_X]
    linarith [hv i]
  have h₁ := (coeffNorm_substitute_le (fun _ => zero_le_one) (fun _ => 1+u) _ hf p).trans
    (polynomial_dilation_bound (by linarith : 1 ≤ 1+u) p hd)
  have h₂ := jetNorm_le_coeffNorm (translate v p) ((translate_degree v p).trans hd)
  have h₃ := coeffNorm_le_jetNorm p hd
  calc
    _ ≤ Real.sqrt (L.factorial : ℝ) * ((1+u)^L * coeffNorm (fun _ => 1) p) :=
      h₂.trans (mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg _))
    _ ≤ Real.sqrt (L.factorial : ℝ) * ((1+u)^L * ((((L+1)^n : ℕ) : ℝ) * jetNorm p)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃ (by positivity)) (Real.sqrt_nonneg _)
    _ = _ := by unfold transportConstant; ring

/-- Comparing any two centers uses only their coordinate differences. -/
theorem center_change {u : ℝ} (hu : 0 ≤ u) (a b : Fin n → ℂ)
    (hab : ∀ i, ‖a i - b i‖ ≤ u) (p : Poly n) (hd : p.totalDegree ≤ L) :
    jetNorm (translate a p) ≤ transportConstant n L * (1+u)^L * jetNorm (translate b p) := by
  simpa only [translate_translate,add_sub_cancel] using translate_bound hu (a-b) hab (translate b p)
    ((translate_degree b p).trans hd)

/-- The coordinate routing may repeat the same physical coordinate in any number
of independent slots. Both center comparisons use the same Euclidean distance. -/
theorem repeated_centers {k : ℕ} (route : Fin n → Fin k) (a b : EuclideanSpace ℂ (Fin k))
    (p : Poly n) (hd : p.totalDegree ≤ L) :
    let K := transportConstant n L * (1+‖a-b‖)^L
    let A := translate (fun i => a (route i)) p
    let B := translate (fun i => b (route i)) p
    jetNorm A ≤ K * jetNorm B ∧ jetNorm B ≤ K * jetNorm A := by
  constructor
  · exact center_change (norm_nonneg (a-b)) _ _ (fun i => PiLp.norm_apply_le (a-b) (route i)) p hd
  · apply center_change (norm_nonneg (a-b))
    · intro i
      rw [norm_sub_rev]
      exact PiLp.norm_apply_le (a-b) (route i)
    · exact hd

/-- Adjoin one independent Gaussian slot to a coefficient space with squared
cost ν. This definition iterates for nested polynomial jets. -/
def slotSq {R : Type*} [CommSemiring R] (ν : R → ℝ) (p : MvPolynomial (Fin n) R) : ℝ :=
  ∑ a ∈ p.support, factorialWeight a * ν (p.coeff a)

theorem slotSq_nonneg {R : Type*} [CommSemiring R] (ν : R → ℝ) (hν : ∀ x, 0 ≤ ν x)
    (p : MvPolynomial (Fin n) R) : 0 ≤ slotSq ν p :=
  Finset.sum_nonneg (fun a _ => mul_nonneg (factorialWeight_nonneg a) (hν _))

@[simp] theorem slotSq_zero {R : Type*} [CommSemiring R] (ν : R → ℝ) :
    slotSq ν (0 : MvPolynomial (Fin n) R) = 0 := by simp [slotSq]

theorem zero_slot_le {R : Type*} [CommSemiring R] (ν : R → ℝ) (hν : ∀ x, 0 ≤ ν x)
    (h₀ : ν 0 = 0) (p : MvPolynomial (Fin n) R) :
    ν (eval (0 : Fin n → R) p) ≤ slotSq ν p := by
  classical
  rw [eval_zero,constantCoeff_eq]
  by_cases hm : 0 ∈ p.support
  · have h := Finset.single_le_sum (s := p.support) (f := fun a => factorialWeight a * ν (p.coeff a))
      (fun a _ => mul_nonneg (factorialWeight_nonneg _) (hν _)) hm
    simpa only [factorialWeight,Finsupp.zero_apply,Nat.factorial_zero,Nat.cast_one,
      Finset.prod_const_one,one_mul,slotSq] using h
  · rw [not_mem_support_iff.mp hm,h₀]
    exact slotSq_nonneg ν hν p

theorem zero_joint (g : Joint n) :
    fockSq (eval (0 : Fin n → Poly n) g) ≤ jointSq g :=
  zero_slot_le fockSq fockSq_nonneg (fockSq_zero _) g

/-- Remove the first flat variable by evaluation at zero. -/
def dropOne (p : Poly (n+1)) : Poly n := (finSuccEquiv ℂ n p).coeff 0

theorem dropOne_eval (p : Poly (n+1)) (x : Fin n → ℂ) :
    eval x (dropOne p) = eval (Fin.cons 0 x) p := by
  rw [eval_eq_eval_mv_eval' x 0 p]
  simp [dropOne,Polynomial.coeff_zero_eq_eval_zero]

theorem dropOne_le (p : Poly (n+1)) : fockSq (dropOne p) ≤ fockSq p := by
  classical
  let e (a : Fin n →₀ ℕ) := a.cons 0
  let f (b : Fin (n+1) →₀ ℕ) := factorialWeight b * Complex.normSq (p.coeff b)
  have hw (a : Fin n →₀ ℕ) : factorialWeight (e a) = factorialWeight a := by
    simp [factorialWeight,e,Fin.prod_univ_succ]
  have hh (a : Fin n →₀ ℕ) : (dropOne p).coeff a = p.coeff (e a) := finSuccEquiv_coeff_coeff a p 0
  have hs : (dropOne p).support.image e ⊆ p.support := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    rw [mem_support_iff,← hh a]
    exact mem_support_iff.mp ha
  calc
    _ = ∑ a ∈ (dropOne p).support, f (e a) := by simp only [fockSq,f,hw,hh]
    _ = ∑ b ∈ (dropOne p).support.image e, f b :=
      (Finset.sum_image (fun _ _ _ _ h => Finsupp.cons_right_injective 0 h)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun i _ _ => mul_nonneg (factorialWeight_nonneg _) (Complex.normSq_nonneg _))

/-- A block of q flat coordinates, such as one whole Gaussian slot, set to zero. -/
def dropBlock (q : ℕ) : Poly (n+q) → Poly n := match q with
  | 0 => id
  | m+1 => fun p => dropBlock m (dropOne p)

def zeroPad (q : ℕ) (x : Fin n → ℂ) : Fin (n+q) → ℂ := match q with
  | 0 => x
  | m+1 => Fin.cons 0 (zeroPad m x)

theorem dropBlock_eval (q : ℕ) (x : Fin n → ℂ) (p : Poly (n+q)) :
    eval x (dropBlock q p) = eval (zeroPad q x) p := by
  induction q with
  | zero => rfl
  | succ q ih => exact (ih (dropOne p)).trans (dropOne_eval p (zeroPad q x))

theorem dropBlock_le (q : ℕ) (p : Poly (n+q)) : fockSq (dropBlock q p) ≤ fockSq p := by
  induction q with
  | zero => rfl
  | succ q ih => exact (ih (dropOne p)).trans (dropOne_le p)

end AD470.JetTransport
