import AD470.FormClosure
import AD470.FixedComplex

/-! Polynomial matrices act on the distributional exterior complex in fixed
physical coordinates. All integrations by parts use compact test functions. -/
noncomputable section
open MeasureTheory Complex
open scoped ContDiff BigOperators
namespace AD470.WeakPolynomialMatrix
open WeakDolbeault FormRows FormClosure
variable {d s k : ℕ}

def coeff (p : Poly d) (x : Space d) := MvPolynomial.eval x p

theorem regular (p : Poly d) : ContDiff ℂ ∞ (coeff p) := by
  change ContDiff ℂ ∞ (fun x => MvPolynomial.eval x p)
  induction p using MvPolynomial.induction_on with
  | C z => simp only [MvPolynomial.eval_C]; exact contDiff_const
  | add p q hp hq => simpa [coeff] using hp.add hq
  | mul_X p i hp => simpa [coeff] using hp.mul (contDiff_apply ℂ ℂ i)

theorem partial_zero (p : Poly d) (j : Fin d) (x : Space d) : dbarCoord j (coeff p) x = 0 := by
  have hd := ((regular p).differentiable (by simp) x).hasFDerivAt.restrictScalars ℝ
  rw [dbarCoord,hd.fderiv]
  have hdj : (Pi.single j I : Space d) = I • (Pi.single j (1:ℂ) : Space d) := by
    funext i
    by_cases hi : i=j <;> simp [Pi.single_apply,hi]
  rw [hdj]
  change ((fderiv ℂ (coeff p) x) (Pi.single j 1) + I * (fderiv ℂ (coeff p) x) (I • (Pi.single j 1 : Space d))) / 2 = 0
  rw [map_smul,smul_eq_mul,← mul_assoc,I_mul_I,neg_one_mul,add_neg_cancel,zero_div]

def fieldMap (P : Matrix (Fin k) (Fin s) (Poly d)) : (Space d → Fin s → ℂ) →+ (Space d → Fin k → ℂ) where
  toFun f x := (P.map (MvPolynomial.eval x)).mulVec (f x)
  map_zero' := by funext x; exact Matrix.mulVec_zero _
  map_add' f g := by funext x; exact Matrix.mulVec_add .. 

def act (P : Matrix (Fin k) (Fin s) (Poly d)) (u : Fields d s) : Fields d k := fun t => fieldMap P (u t)

theorem measured (P : Matrix (Fin k) (Fin s) (Poly d)) (u : Fields d s)
    (hu : ∀ t, Measurable (u t)) (t) : Measurable (act P u t) := by
  apply measurable_pi_iff.mpr
  intro a
  change Measurable (fun x => ∑ i, coeff (P a i) x * u t x i)
  apply Finset.measurable_sum
  intro i _
  exact (regular (P a i)).continuous.measurable.mul ((measurable_pi_apply i).comp (hu t))

theorem pure_act (P : Matrix (Fin k) (Fin s) (Poly d)) {u : Fields d s} {q : ℕ}
    (hu : ExteriorHomotopy.Pure u q) : ExteriorHomotopy.Pure (act P u) q := by
  intro t ht
  exact (congrArg (fieldMap P) (hu t ht)).trans (map_zero _)

theorem weakD_act (P : Matrix (Fin k) (Fin s) (Poly d)) {u v : Fields d s}
    (hu : Local u) (hv : Local v) (hw : WeakD u v) : WeakD (act P u) (act P v) := by
  intro t a φ hφ hc
  let f := fun j x i => row d t u j x i
  let A := fun i => coeff (P a i)
  have hA (i) : ContDiff ℝ ∞ (A i) := (regular _).restrict_scalars ℝ
  have H (i) := hw t i (fun x => A i x * φ x) ((hA i).mul hφ) hc.mul_left
  have hleft (j i) : Integrable (fun x => f j x i * (A i x * dbarCoord j φ x)) (ProductKernel.flat d) :=
    integrable_test (row_local hu t j i) ((hA i).continuous.mul (partial_continuous _ hφ))
      (partial_compact j hc).mul_left
  have hright (i) : Integrable (fun x => v t x i * (A i x * φ x)) (ProductKernel.flat d) :=
    integrable_test (hv t i) ((hA i).continuous.mul hφ.continuous) hc.mul_left
  have htest (i j x) : dbarCoord j (fun x => A i x * φ x) x = A i x * dbarCoord j φ x := by
    rw [partial_mul _ _ _ _ ((hA i).differentiable (by simp) _) (hφ.differentiable (by simp) _),
      show dbarCoord j (A i) x = 0 from partial_zero ..,zero_mul,add_zero]
  have hl (j x) : row d t (act P u) j x a * dbarCoord j φ x =
      ∑ i, f j x i * (A i x * dbarCoord j φ x) := by
    rw [show row d t (act P u) j = fieldMap P (row d t u j) from row_map _ _ _ _ _]
    change (∑ i, A i x * f j x i) * _ = _
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hr (x) : act P v t x a * φ x = ∑ i, v t x i * (A i x * φ x) := by
    change (∑ i, A i x * v t x i) * _ = _
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [htest] at H
  simp_rw [hl,hr,integral_finset_sum _ (fun i _ => hleft _ i), integral_finset_sum _ (fun i _ => hright i)]
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => H i

theorem row_sub (u v : Fields d s) (t j) : row d t (u-v) j = row d t u j - row d t v j := by
  rcases row_selection (Space d → Fin s → ℂ) d t j with h | ⟨a,h|h⟩ <;> simp [h]
  abel

theorem weakD_sub {u v a b : Fields d s} (hu : Local u) (hv : Local v) (ha : Local a) (hb : Local b)
    (hua : WeakD u a) (hvb : WeakD v b) : WeakD (u-v) (a-b) := by
  intro t i φ hφ hc
  have hf (f : Fields d s) (hl : Local f) (j) :=
    integrable_test (row_local hl t j i) (partial_continuous j hφ) (partial_compact j hc)
  simp only [row_sub,Pi.sub_apply,sub_mul,integral_sub (hf u hu _) (hf v hv _),
    integral_sub (integrable_test (ha t i) hφ.continuous hc) (integrable_test (hb t i) hφ.continuous hc),
    Finset.sum_sub_distrib,hua t i φ hφ hc,hvb t i φ hφ hc]
  abel

end AD470.WeakPolynomialMatrix
