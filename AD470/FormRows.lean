import AD470.ExteriorHomotopy
import AD470.DolbeaultMollify
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Signed coefficient rows for the exterior differential and the actual
distributional test on the normalized product of complex lines. -/
noncomputable section
open MeasureTheory Complex
open scoped BigOperators ContDiff
namespace AD470.FormRows
open ExteriorHomotopy WeakDolbeault

def row {X : Type*} [AddCommGroup X] : (k : ℕ) → (Fin k → Bool) → Form X k → Fin k → X
  | 0, _, _, j => Fin.elim0 j
  | k+1, t, u, j => Fin.cases (if t 0 then part false u (Fin.tail t) else 0)
      (fun i => if t 0 then -row k (Fin.tail t) (part true u) i
        else row k (Fin.tail t) (part false u) i) j

theorem differential_eq_row {X : Type*} [AddCommGroup X] (k : ℕ)
    (D : Fin k → X →+ X) (u : Form X k) (t : Fin k → Bool) :
    differential k D u t = ∑ j, D j (row k t u j) := by
  induction k with
  | zero => simp [differential]
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    cases h : t 0 <;>
      simp [differential, pair, row, h, ExteriorHomotopy.lift, ih, Fin.tail_def, sub_eq_add_neg]

def WeakD {k s : ℕ} (u v : Form (Space k → Fin s → ℂ) k) : Prop :=
  ∀ t a, WeakRow (ProductKernel.flat k) (fun j x => row k t u j x a) (fun x => v t x a)

theorem row_map {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (T : X →+ Y)
    (k : ℕ) (t : Fin k → Bool) (u : Form X k) (j : Fin k) :
    row k t (fun b => T (u b)) j = T (row k t u j) := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    refine Fin.cases ?_ (fun l => ?_) j <;> cases h : t 0 <;>
      simp only [row, Fin.cases_zero, Fin.cases_succ, h, Bool.false_eq_true,
        ↓reduceIte, map_zero, map_neg, part] <;> first | exact ih .. | exact congrArg Neg.neg (ih ..)

theorem row_cases {X : Type*} [AddCommGroup X] (k : ℕ) (t : Fin k → Bool) (u : Form X k)
    (j : Fin k) : row k t u j = 0 ∨ ∃ b, row k t u j = u b ∨ row k t u j = -(u b) := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    refine Fin.cases ?_ (fun l => ?_) j
    · cases h : t 0
      · exact Or.inl (by simp [row,h])
      · exact Or.inr ⟨Fin.cons false (Fin.tail t), Or.inl (by simp [row,h,part])⟩
    · cases h : t 0
      · rcases ih (Fin.tail t) (part false u) l with hz | ⟨b, he⟩
        · exact Or.inl (by simp [row,h,hz])
        · exact Or.inr ⟨Fin.cons false b, by simpa [row,h,part] using he⟩
      · rcases ih (Fin.tail t) (part true u) l with hz | ⟨b, hp | hn⟩
        · exact Or.inl (by simp [row,h,hz])
        · exact Or.inr ⟨Fin.cons true b, Or.inr (by simp [row,h,hp,part])⟩
        · exact Or.inr ⟨Fin.cons true b, Or.inl (by simp [row,h,hn,part])⟩

attribute [local instance] DolbeaultMollify.flatHaar

theorem weakPartial_smooth {k : ℕ} (j : Fin k) (f : Space k → ℂ)
    (hf : ContDiff ℝ ∞ f) : WeakPartial (ProductKernel.flat k) j f (dbarCoord j f) := by
  intro φ hφ hc
  let μ := ProductKernel.flat k
  let F := fun v x => fderiv ℝ f x v * φ x
  let G := fun v x => f x * fderiv ℝ φ x v
  have cont {g : Space k → ℂ} (hg : ContDiff ℝ ∞ g) (v : Space k) :
      Continuous (fun x => fderiv ℝ g x v) :=
    (hg.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)
  have hF (v) : Integrable (F v) μ :=
    ((cont hf v).mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hG (v) : Integrable (G v) μ :=
    (hf.continuous.mul (cont hφ v)).integrable_of_hasCompactSupport ((hc.fderiv_apply ℝ v).mul_left)
  have hp (v) : (∫ x, G v x ∂μ) = -(∫ x, F v x ∂μ) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hF v) (hG v)
      ((hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
      (hf.differentiable (by simp)) (hφ.differentiable (by simp))
  let a : Space k := Pi.single j (1 : ℂ)
  let b : Space k := Pi.single j I
  have he (x) : f x * dbarCoord j φ x = (G a x + I * G b x) * (2:ℂ)⁻¹ := by
    dsimp [dbarCoord, G, a, b]; ring
  have hd (x) : dbarCoord j f x * φ x = (F a x + I * F b x) * (2:ℂ)⁻¹ := by
    dsimp [dbarCoord, F, a, b]; ring
  change (∫ x, f x * dbarCoord j φ x ∂μ) = -(∫ x, dbarCoord j f x * φ x ∂μ)
  simp_rw [he, hd]
  rw [integral_mul_const, integral_mul_const, integral_add (hG a) ((hG b).const_mul _),
    integral_add (hF a) ((hF b).const_mul _), integral_const_mul, integral_const_mul, hp, hp]
  ring

/-- Pointwise differentiation against the signed exterior rows implies the
distributional identity, for arbitrary smooth fields on the full space. -/
theorem weakD_of_classical {k s : ℕ} (u v : Form (Space k → Fin s → ℂ) k)
    (hu : ∀ b i, ContDiff ℝ ∞ (fun x => u b x i))
    (hd : ∀ t i x, (∑ j, dbarCoord j (fun y => row k t u j y i) x) = v t x i) :
    WeakD u v := by
  intro t i φ hφ hc
  let f := fun j x => row k t u j x i
  have hs (j) : ContDiff ℝ ∞ (f j) := by
    rcases row_cases k t u j with hz | ⟨b,hp|hn⟩
    · simpa only [f,hz,Pi.zero_apply] using (contDiff_const : ContDiff ℝ ∞ (fun _ : Space k => (0:ℂ)))
    · simpa only [f,hp] using hu b i
    · simpa only [f,hn,Pi.neg_apply] using (hu b i).neg
  have hi (j) : Integrable (fun x => dbarCoord j (f j) x * φ x) (ProductKernel.flat k) :=
    ((partial_continuous j (hs j)).mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  calc
    _ = ∑ j, -(∫ x, dbarCoord j (f j) x * φ x ∂ProductKernel.flat k) :=
      Finset.sum_congr rfl (fun j _ => weakPartial_smooth j (f j) (hs j) φ hφ hc)
    _ = -(∫ x, (∑ j, dbarCoord j (f j) x) * φ x ∂ProductKernel.flat k) := by
      simp only [Finset.sum_neg_distrib,Finset.sum_mul,integral_finset_sum _ (fun j _ => hi j)]
    _ = _ := by simp_rw [show ∀ x, (∑ j, dbarCoord j (f j) x) = v t x i from hd t i]

end AD470.FormRows
