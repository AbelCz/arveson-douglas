import AD470.WeightedFirstLift
import AD470.WeightedHigherLift

/-! A single fixed ideal complex and center-independent local lifting data
at every finite level of the Čech construction. -/
noncomputable section
open Metric
open scoped BigOperators Matrix
namespace AD470.CechLift
open FixedComplex GaussianTwist
open LocalKernel (Radius)

variable {d : ℕ}
abbrev V (I : Ideal (Poly d)) (L n : ℕ) := Fin (sequence I L n).source → ℂ
def evalP (p : Poly d) (z : E d) : ℂ := MvPolynomial.eval (fun i => z i) p
def image (I : Ideal (Poly d)) (L n : ℕ) (z : E d) (v : V I L n) :=
  ((sequence I L n).matrix.map (MvPolynomial.eval (fun i => z i))).mulVec v
def size (I : Ideal (Poly d)) (L n : ℕ) (z : E d) (v : V I L n) := fiber I L n z v * half z

theorem evalP_holomorphic (p : Poly d) : Differentiable ℂ (evalP p) := by
  unfold evalP
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin d => ℂ) i).differentiable

def halfRadius (r : Radius) : Radius :=
  ⟨r.val/2,half_pos r.property.1,(half_le_self r.property.1.le).trans r.property.2⟩

def shrink (r δ : Radius) : Radius :=
  ⟨r.val*δ.val/4,div_pos (mul_pos r.property.1 δ.property.1) (by norm_num),by
    have h := mul_le_of_le_one_right r.property.1.le δ.property.2
    linarith [r.property.2]⟩

def radii (η : Radius) (δ : ℕ → Radius) : ℕ → Radius
  | 0 => halfRadius η
  | n+1 => shrink (radii η δ n) (δ n)

theorem radii_decrease (η : Radius) (δ : ℕ → Radius) (n : ℕ) :
    (radii η δ (n+1)).val ≤ (radii η δ n).val := by
  change (radii η δ n).val*(δ n).val/4 ≤ _
  linarith [mul_le_of_le_one_right (radii η δ n).property.1.le (δ n).property.2,(radii η δ n).property.1]

/-- A tuple at level n+1 uses the preceding ball of half radius as its
input. The verified lift extends to twice the indicated output radius. -/
structure Tower (I : Ideal (Poly d)) where
  L : ℕ
  radius : ℕ → Radius
  decreases : Antitone (fun n => (radius n).val)
  cost : ℕ → ℝ
  cost_nonneg : ∀ n, 0 ≤ cost n
  seed : ∀ (p : Poly d), p ∈ I → ∀ (a : E d) (M : ℝ),
    (∀ z ∈ ball a 1, ‖evalP p z‖ * half z ≤ M) →
    ∃ v : E d → V I L 0, DifferentiableOn ℂ v (ball a (2*(radius 0).val)) ∧
      ∀ z ∈ ball a (2*(radius 0).val), image I L 0 z (v z) 0 = evalP p z ∧ size I L 0 z (v z) ≤ cost 0*M
  step : ∀ n (a : E d) (F : E d → V I L n) (M : ℝ),
    DifferentiableOn ℂ F (ball a ((radius n).val/2)) →
    (∀ z ∈ ball a ((radius n).val/2), image I L n z (F z) = 0) →
    (∀ z ∈ ball a ((radius n).val/2), size I L n z (F z) ≤ M) →
    ∃ v : E d → V I L (n+1), DifferentiableOn ℂ v (ball a (2*(radius (n+1)).val)) ∧
      ∀ z ∈ ball a (2*(radius (n+1)).val), image I L (n+1) z (v z) = F z ∧
        size I L (n+1) z (v z) ≤ cost (n+1)*M

private theorem from_generators {s m : ℕ} (A : Fin s → Poly d) (hA : ∀ j,(A j).totalDegree ≤ m) :
    Nonempty (Tower (Ideal.span (Set.range A))) := by
  let I := Ideal.span (Set.range A)
  obtain ⟨L,_,η,hseed⟩ := WeightedFirstLift.uniform d m s
  let one : Radius := ⟨1,zero_lt_one,le_rfl⟩
  obtain ⟨K,hK,h0⟩ := hseed one
  choose C hC δ hs using fun n => WeightedHigherLift.physical I L n
  let b := radii η δ
  let cost : ℕ → ℝ := fun n => Nat.casesOn n K (fun j => WeightedHigherLift.bound I L j (halfRadius (b j)) (C j))
  have hcost (n : ℕ) : 0 ≤ cost n := by
    cases n with
    | zero => exact hK
    | succ j => exact WeightedHigherLift.bound_nonneg I L j _ (hC j)
  refine ⟨⟨L,b,antitone_nat_of_succ_le (radii_decrease η δ),cost,hcost,?_,?_⟩⟩
  · intro p hp a M hM
    obtain ⟨g,hg⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
    have he z : ∑ j, MvPolynomial.eval (fun i => z i) (A j)*evalP (g j) z = evalP p z := by
      rw [← hg]
      simp only [evalP,map_sum,map_mul,mul_comm]
    have hh := h0 A hA a (evalP p) M (evalP_holomorphic p).differentiableOn hM
      ⟨fun j => evalP (g j),fun j => (evalP_holomorphic (g j)).differentiableOn,fun z _ => he z⟩
    have hr : one.val*η.val = 2*(b 0).val := by change 1*η.val=2*(η.val/2); ring
    simpa only [hr] using hh
  · intro n a F M hhol hker hb
    have hh := hs n (halfRadius (b n)) a F M hhol hker hb
    have hr : (halfRadius (b n)).val * (δ n).val = 2*(b (n+1)).val := by
      change ((b n).val/2)*(δ n).val = 2*((b n).val*(δ n).val/4)
      ring
    simpa only [hr] using hh

theorem tower_exists (I : Ideal (Poly d)) : Nonempty (Tower I) := by
  obtain ⟨s,m,A,he,hA⟩ := finite_generating_row I
  exact he ▸ from_generators A hA

/-- Every level up to N admits a single choice of the support scale. -/
theorem finite_scale {I : Ideal (Poly d)} (T : Tower I) (N : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ n ≤ N, 10*η < (T.radius n).val := by
  refine ⟨(T.radius N).val/20,div_pos (T.radius N).property.1 (by norm_num),?_⟩
  intro n hn
  linarith [T.decreases hn,(T.radius N).property.1]

end AD470.CechLift
