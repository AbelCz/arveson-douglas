import AD470.CutoffRowEnergy
import AD470.MollifyApprox
import AD470.FormRows

/-! Iterated weighted graph approximation of a distributionally closed exterior
form. Every component uses the same cutoff and the same mollifier. -/
noncomputable section
open MeasureTheory Filter Complex
open scoped Topology ContDiff BigOperators
namespace AD470.GraphApprox
open WeakDolbeault GraphCore ExteriorHomotopy FormRows FixedComplex MollifyApprox
abbrev Fields (d s : ℕ) := Form (Space d → Fin s → ℂ) d
variable {d s : ℕ}

def cut (m : ℕ) (b : Fields d s) : Fields d s := fun t x => cutoff m x • b t x
def comm (m : ℕ) (b : Fields d s) : Fields d s := fun t x =>
  ∑ j, dbarCoord j (cutoff m) x • row d t b j x
def approx (m l : ℕ) (b : Fields d s) : Fields d s := fun t => avg l (cut m b t)
def derivApprox (m l : ℕ) (b : Fields d s) : Fields d s := fun t => avg l (comm m b t)

def Error (I : Ideal (Poly d)) (L r : ℕ) (u v : Fields d (sequence I L r).source) (t : Fin d → Bool) : ℝ :=
  ∫ x, GraphCore.sq I L r (fun x => u t x - v t x) x ∂ProductKernel.flat d

private theorem row_signed {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (T : X → Y) (h0 : T 0 = 0) (hn : ∀ v, T (-v) = -T v) (k : ℕ)
    (t : Fin k → Bool) (u : Form X k) (j : Fin k) : row k t (fun b => T (u b)) j = T (row k t u j) := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    refine Fin.cases ?_ (fun l => ?_) j <;> cases h : t 0 <;>
      simp only [row,Fin.cases_zero,Fin.cases_succ,h,Bool.false_eq_true,↓reduceIte,h0,hn,part] <;>
        first | exact ih .. | exact congrArg Neg.neg (ih ..)

private theorem avg_zero (l : ℕ) : avg l (0 : Space d → Fin s → ℂ) = 0 := by
  funext x
  simp [avg,MeasureTheory.convolution_def]

private theorem avg_neg (l : ℕ) (f : Space d → Fin s → ℂ) : avg l (-f) = -avg l f := by
  funext x
  simp [avg,MeasureTheory.convolution_def,integral_neg]

private theorem row_cut (m : ℕ) (b : Fields d s) (t) (j) :
    row d t (cut m b) j = fun x => cutoff m x • row d t b j x := by
  exact row_signed (fun (v : Space d → Fin s → ℂ) x => cutoff m x • v x) (by ext; simp) (fun _ => by ext; simp) _ _ _ _

private theorem row_approx (m l : ℕ) (b : Fields d s) (t) (j) :
    row d t (approx m l b) j = avg l (row d t (cut m b) j) :=
  row_signed (avg l) (avg_zero l) (avg_neg l) _ _ _ _

private theorem row_meas (b : Fields d s) (hm : ∀ t, Measurable (b t)) (t) (j) :
    Measurable (row d t b j) := by
  rcases row_cases d t b j with hz | ⟨b',h|h⟩
  · rw [hz]; exact measurable_const
  · rw [h]; exact hm _
  · rw [h]; exact (hm _).neg

private theorem row_integ (I : Ideal (Poly d)) (L r : ℕ) (b : Fields d (sequence I L r).source)
    (hf : ∀ t, Integrable (GraphCore.sq I L r (b t)) (ProductKernel.flat d)) (t) (j) :
    Integrable (GraphCore.sq I L r (row d t b j)) (ProductKernel.flat d) := by
  rcases row_cases d t b j with hz | ⟨b',h|h⟩
  · rw [hz]
    have he : GraphCore.sq I L r 0 = (fun _ => 0) := by
      funext x; simp [GraphCore.sq,size,ProductKernel.length,← FrozenIsometry.change_norm]
    rw [he]
    exact
      (integrable_zero _ _ _ : Integrable (fun _ : Space d => (0:ℝ)) (ProductKernel.flat d))
  · rw [h]; exact hf _
  · rw [h]
    have he : GraphCore.sq I L r (-b b') = GraphCore.sq I L r (b b') := by
      funext x; simp only [GraphCore.sq,size,ProductKernel.length,← FrozenIsometry.change_norm,Pi.neg_apply,map_neg,norm_neg]
    exact he.symm ▸ hf b'

private theorem cut_compact (m : ℕ) (b : Fields d s) (t) : HasCompactSupport (cut m b t) :=
  (cutoff_compact m).mono (Function.support_smul_subset_left (cutoff m) (b t))

private theorem comm_compact (m : ℕ) (b : Fields d s) (t) : HasCompactSupport (comm m b t) := by
  apply (cutoff_compact m).mono'
  intro x hx
  by_contra hn
  have h := fderiv_of_not_mem_tsupport ℝ hn
  exact hx (by simp [comm,dbarCoord,h])

private theorem cut_integ (I : Ideal (Poly d)) (L r : ℕ) (m : ℕ) (b : Fields d (sequence I L r).source)
    (hf : ∀ t, Integrable (GraphCore.sq I L r (b t)) (ProductKernel.flat d)) (t) :
    Integrable (GraphCore.sq I L r (cut m b t)) (ProductKernel.flat d) := by
  have he (x : Space d) : GraphCore.sq I L r (cut m b t) x = ‖cutoff m x‖^2 * GraphCore.sq I L r (b t) x := by
    simp only [GraphCore.sq,cut,size_smul,mul_pow]
  rw [show GraphCore.sq I L r (cut m b t) = _ from funext he]
  apply (hf t).mono' (((cutoff_diff m).continuous.norm.pow 2).aestronglyMeasurable.mul (hf t).1)
  apply Eventually.of_forall
  intro x
  have hsq : 0 ≤ GraphCore.sq I L r (b t) x := sq_nonneg _
  change ‖‖cutoff m x‖^2 * GraphCore.sq I L r (b t) x‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hsq)]
  exact mul_le_of_le_one_left hsq (by simpa using pow_le_pow_left₀ (norm_nonneg _) (cutoff_norm m x) 2)

structure Data (I : Ideal (Poly d)) (L r : ℕ) (b : Fields d (sequence I L r).source) : Prop where
  regular : ∀ m l t, ContDiff ℝ ∞ (approx m l b t) ∧ HasCompactSupport (approx m l b t)
  regular_deriv : ∀ m l t, ContDiff ℝ ∞ (derivApprox m l b t) ∧ HasCompactSupport (derivApprox m l b t)
  vacuum : ∀ m l, approx m l b (fun _ => false) = 0
  classical_row : ∀ m l t i x, (∑ j, dbarCoord j (fun y => row d t (approx m l b) j y i) x) = derivApprox m l b t x i
  smooth_limit : ∀ m t, Tendsto (fun l => Error I L r (approx m l b) (cut m b) t) atTop (𝓝 0)
  smooth_deriv_limit : ∀ m t, Tendsto (fun l => Error I L r (derivApprox m l b) (comm m b) t) atTop (𝓝 0)
  cutoff_limit : ∀ t, Tendsto (fun m => Error I L r (cut m b) b t) atTop (𝓝 0)
  cutoff_deriv_limit : ∀ t, Tendsto (fun m => Error I L r (comm m b) 0 t) atTop (𝓝 0)
  cut_finite : ∀ m t, Measurable (cut m b t) ∧ Integrable (GraphCore.sq I L r (cut m b t)) (ProductKernel.flat d)
  comm_finite : ∀ m t, Measurable (comm m b t) ∧ Integrable (GraphCore.sq I L r (comm m b t)) (ProductKernel.flat d)

theorem graph (I : Ideal (Poly d)) (L r : ℕ) (b : Fields d (sequence I L r).source)
    (hm : ∀ t, Measurable (b t))
    (hf : ∀ t, Integrable (GraphCore.sq I L r (b t)) (ProductKernel.flat d))
    (hclosed : WeakD b 0) (hvac : b (fun _ => false) = 0) : Data I L r b := by
  have hcM (m : ℕ) (t) : Measurable (cut m b t) := (cutoff_diff m).continuous.measurable.smul (hm t)
  have hdM (m : ℕ) (t) : Measurable (comm m b t) := Finset.measurable_sum _ fun j _ =>
    (partial_continuous j (cutoff_diff m)).measurable.smul (row_meas b hm t j)
  have hE (t) := CutoffRowEnergy.row_energy (row d t b) (row_meas b hm t) (row_integ I L r b hf t)
  have hdI (m : ℕ) (t) : Integrable (GraphCore.sq I L r (comm m b t)) (ProductKernel.flat d) := (hE t).1 m
  have hcI := fun m t => cut_integ I L r m b hf t
  have hlc (m : ℕ) (t) := locallyIntegrable_of_energy I L r (cut m b t) (hcM m t) (hcI m t)
  have hld (m : ℕ) (t) := locallyIntegrable_of_energy I L r (comm m b t) (hdM m t) (hdI m t)
  have hrow (m : ℕ) : WeakD (cut m b) (comm m b) := by
    intro t i
    let T : Coeff I L r →L[ℝ] ℂ := ContinuousLinearMap.proj i
    have hl (j : Fin d) := locallyIntegrable_of_energy I L r _ (row_meas b hm t j) (row_integ I L r b hf t j)
    have hli (j : Fin d) : LocallyIntegrable (fun x => row d t b j x i) (ProductKernel.flat d) :=
      fun z => ((hl j) z).imp fun K hK => ⟨hK.1,T.integrable_comp hK.2⟩
    have h := cutoff_row hli (g := (fun _ => (0:ℂ))) locallyIntegrable_zero (hclosed t i) (cutoff_diff m)
    simpa only [row_cut,comm,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_zero,zero_add] using h
  refine ⟨fun m l t => ⟨avg_regular _ (hlc m t) _,avg_compact _ (cut_compact m b t) _⟩,
    fun m l t => ⟨avg_regular _ (hld m t) _,avg_compact _ (comm_compact m b t) _⟩,?_,?_,
    fun m t => avg_weighted _ (hcM m t) (cut_compact m b t) (hcI m t),
    fun m t => avg_weighted _ (hdM m t) (comm_compact m b t) (hdI m t),
    fun t => cutoff_converges I L r (b t) (hf t),?_,
    fun m t => ⟨hcM m t,hcI m t⟩, fun m t => ⟨hdM m t,hdI m t⟩⟩
  · intro m l
    have he : cut m b (fun _ => false) = 0 := by funext x; simp [cut,hvac]
    exact he.symm ▸ avg_zero l
  · intro m l t i x
    have hl (j : Fin d) := locallyIntegrable_of_energy I L r _ (row_meas _ (hcM m) t j)
      (row_integ I L r _ (hcI m) t j)
    let T : Coeff I L r →L[ℝ] ℂ := ContinuousLinearMap.proj i
    have hli (j : Fin d) : LocallyIntegrable (fun x => row d t (cut m b) j x i) (ProductKernel.flat d) :=
      fun z => ((hl j) z).imp fun K hK => ⟨hK.1,T.integrable_comp hK.2⟩
    simp only [row_approx,derivApprox]
    simp_rw [avg_apply _ (hl _) _ _ _,avg_apply _ (hld m t) _ _ _]
    exact avg_row hli (hrow m t i) l x
  · intro t
    simpa only [Error,Pi.zero_apply,sub_zero] using (hE t).2.2

end AD470.GraphApprox
