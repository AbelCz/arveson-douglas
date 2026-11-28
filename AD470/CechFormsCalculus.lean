import AD470.CechForms
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Commutation of the physical Wirtinger derivatives and nilpotence of their
signed exterior differential on smooth coefficient functions. -/
noncomputable section
open Complex
open scoped ContDiff BigOperators
namespace AD470.CechFormsCalculus
open WeakDolbeault ExteriorHomotopy FormRows
variable {d : ℕ}

private def direction (j : Fin d) : (Space d →L[ℝ] ℂ) →L[ℝ] ℂ :=
  ((2:ℂ)⁻¹) • ((ContinuousLinearMap.apply ℝ ℂ (Pi.single j 1)) +
    I • ContinuousLinearMap.apply ℝ ℂ (Pi.single j I))

private theorem direction_formula (j : Fin d) (T : Space d →L[ℝ] ℂ) : direction j T =
    (T (Pi.single j 1) + I*T (Pi.single j I))/2 := by
  simp only [direction,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.apply_apply,smul_eq_mul]
  ring

private theorem coord_direction (j : Fin d) (f : Space d → ℂ) :
    dbarCoord j f = (direction j) ∘ (fderiv ℝ f) := by
  funext x
  exact (direction_formula j _).symm

theorem coord_smooth (j : Fin d) {f : Space d → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dbarCoord j f) := by
  rw [coord_direction]
  exact (direction j).contDiff.comp (hf.fderiv_right (by simp))

theorem coord_commute (i j : Fin d) {f : Space d → ℂ} (hf : ContDiff ℝ ∞ f) (x : Space d) :
    dbarCoord i (dbarCoord j f) x = dbarCoord j (dbarCoord i f) x := by
  have h (j : Fin d) : fderiv ℝ (dbarCoord j f) x =
      (direction j).comp (fderiv ℝ (fderiv ℝ f) x) := by
    rw [coord_direction]
    exact ((direction j).hasFDerivAt.comp x
      ((hf.fderiv_right (m := 1) (by decide)).differentiable le_rfl x).hasFDerivAt).fderiv
  have hs := hf.contDiffAt.isSymmSndFDerivAt (x := x) (by rw [minSmoothness_of_isRCLikeNormedField]; decide)
  unfold dbarCoord
  change ((fderiv ℝ (dbarCoord j f) x) _ + I*(fderiv ℝ (dbarCoord j f) x) _)/2 =
    ((fderiv ℝ (dbarCoord i f) x) _ + I*(fderiv ℝ (dbarCoord i f) x) _)/2
  rw [h,h]
  simp only [ContinuousLinearMap.comp_apply,direction_formula]
  have h11 := hs (Pi.single i (1:ℂ)) (Pi.single j (1:ℂ))
  have h1I := hs (Pi.single i (1:ℂ)) (Pi.single j I)
  have hI1 := hs (Pi.single i I) (Pi.single j (1:ℂ))
  have hII := hs (Pi.single i I) (Pi.single j I)
  rw [h11,h1I,hI1,hII]
  ring

def alg (d : ℕ) : Subalgebra ℂ (Space d → ℂ) where
  carrier := {f : Space d → ℂ | ContDiff ℝ ∞ f}
  zero_mem' := (contDiff_const : ContDiff ℝ ∞ (fun _ : Space d => (0:ℂ)))
  one_mem' := (contDiff_const : ContDiff ℝ ∞ (fun _ : Space d => (1:ℂ)))
  add_mem' := fun {f g} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) => hf.add hg
  mul_mem' := fun {f g} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) => hf.mul hg
  algebraMap_mem' := fun c => (contDiff_const : ContDiff ℝ ∞ (fun _ : Space d => c))

abbrev S (d : ℕ) := ↥(alg d)

def D (j : Fin d) : S d →+ S d where
  toFun f := ⟨dbarCoord j f,coord_smooth j f.2⟩
  map_zero' := by ext x; simp [dbarCoord]
  map_add' f g := by
    apply Subtype.ext
    funext x
    change dbarCoord j (fun y => f.1 y + g.1 y) x = dbarCoord j f x + dbarCoord j g x
    have hf : ContDiff ℝ ∞ f.1 := f.2
    have hg : ContDiff ℝ ∞ g.1 := g.2
    simp only [dbarCoord,fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
      ContinuousLinearMap.add_apply]
    ring

theorem D_commute (i j : Fin d) (f : S d) : D i (D j f) = D j (D i f) := by
  apply Subtype.ext
  exact funext (coord_commute i j f.2)

theorem D_mul (i : Fin d) (f g : S d) : D i (f*g) = f*D i g + D i f*g := by
  apply Subtype.ext
  have hf : ContDiff ℝ ∞ f.1 := f.2
  have hg : ContDiff ℝ ∞ g.1 := g.2
  exact funext (fun x => partial_mul i _ _ x (hf.differentiable (by simp) _) (hg.differentiable (by simp) _))

private theorem differential_zero {X : Type*} [AddCommGroup X] (k) (A : Fin k → X →+ X) :
    differential k A 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    apply part_ext <;> simp [differential,ih]

def diffHom {X : Type*} [AddCommGroup X] (k) (A : Fin k → X →+ X) : Form X k →+ Form X k where
  toFun := differential k A
  map_zero' := differential_zero k A
  map_add' := differential_add A

theorem square_zero {X : Type*} [AddCommGroup X] (k : ℕ) (A : Fin k → X →+ X)
    (h : ∀ i j v, A i (A j v) = A j (A i v)) (u : Form X k) : differential k A (differential k A u) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ht := ih (Fin.tail A) (fun i j v => h i.succ j.succ v)
    have hc := differential_commutes (Fin.tail A) (A 0) (fun i v => h i.succ 0 v)
    have hsub (v w : Form X k) : differential k (Fin.tail A) (v-w) =
        differential k (Fin.tail A) v - differential k (Fin.tail A) w := (diffHom k (Fin.tail A)).map_sub v w
    apply part_ext <;> simp only [differential,part_pair₀,part_pair₁,part_zero,ht,hsub,hc,sub_zero,sub_self]

end AD470.CechFormsCalculus
