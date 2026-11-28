import AD470.HigherBallLift
import AD470.GaussianTwist

/-! The higher local lifts in the moving Gaussian metric on physical balls. -/

noncomputable section
open scoped BigOperators Matrix
open Metric
namespace AD470.WeightedHigherLift

open FixedComplex GaussianTwist
open LocalKernel (Radius)
variable {k : ℕ}

/-- Cost of freezing the twisted input, lifting it, and returning the output
to the moving Gaussian metric. All factors are independent of the center. -/
def bound (I : Ideal (Poly k)) (L n : ℕ) (ρ : Radius) (C : ℝ) : ℝ :=
  factor I L (n+1) ρ.val *
    ((ρ.val⁻¹^(sequence I L (n+1)).degree * C) *
      (factor I L n ρ.val * Real.exp (ρ.val^2/2)))

theorem bound_nonneg (I : Ideal (Poly k)) (L n : ℕ) (ρ : Radius) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ bound I L n ρ C :=
  mul_nonneg (factor_nonneg _ _ _ ρ.property.1.le)
    (mul_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr ρ.property.1.le) _) hC)
      (mul_nonneg (factor_nonneg _ _ _ ρ.property.1.le) (Real.exp_pos _).le))

/-- A weighted kernel section on B(a,ρ) has an actual holomorphic lift on
B(a,ρδ). The complex differential of the untwisted output equals the original
input, while both norms are evaluated at the moving point z. -/
theorem physical (I : Ideal (Poly k)) (L n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : Radius, ∀ (ρ : Radius) (a : E k),
      let P := sequence I L n
      let P' := sequence I L (n+1)
      ∀ (F : E k → (Fin P.source → ℂ)) (M : ℝ), DifferentiableOn ℂ F (ball a ρ.val) →
        (∀ z ∈ ball a ρ.val, (P.matrix.map (MvPolynomial.eval (fun i => z i))).mulVec (F z) = 0) →
        (∀ z ∈ ball a ρ.val, fiber I L n z (F z) * half z ≤ M) →
        ∃ v : E k → (Fin P'.source → ℂ), DifferentiableOn ℂ v (ball a (ρ.val*δ.val)) ∧
          ∀ z ∈ ball a (ρ.val*δ.val),
            (P'.matrix.map (MvPolynomial.eval (fun i => z i))).mulVec (v z) = F z ∧
            fiber I L (n+1) z (v z) * half z ≤ bound I L n ρ C * M := by
  obtain ⟨C,hC,δ,hs⟩ := HigherBallLift.physical I L n
  refine ⟨C,hC,δ,?_⟩
  intro ρ a
  dsimp only
  intro F M hF hk hM
  let G (z : E k) := twist a z • F z
  have hg : DifferentiableOn ℂ G (ball a ρ.val) := (twist_holomorphic a).differentiableOn.smul hF
  let M' := factor I L n ρ.val * (Real.exp (ρ.val^2/2) * M)
  have hgker (z) (hz : z ∈ ball a ρ.val) :
      ((sequence I L n).matrix.map (MvPolynomial.eval (fun i => z i))).mulVec (G z) = 0 := by
    simp only [G,Matrix.mulVec_smul,hk z hz,smul_zero]
  have hgsize (z) (hz : z ∈ ball a ρ.val) : fiber I L n a (G z) ≤ M' :=
    freeze_input I L n a z (by simpa only [dist_eq_norm] using (mem_ball.mp hz).le) (F z) (hM z hz)
  obtain ⟨w,hw,hrep⟩ := hs a ρ G M' hg hgker hgsize
  refine ⟨fun z => (twist a z)⁻¹ • w z,(inverse_holomorphic a).differentiableOn.smul hw,?_⟩
  intro z hz
  obtain ⟨he,hb⟩ := hrep z hz
  constructor
  · simp only [Matrix.mulVec_smul,he,G,smul_smul,inv_mul_cancel₀ (twist_ne a z),one_smul]
  · have hin : ‖z-a‖ ≤ ρ.val := by
      apply le_trans _ (mul_le_of_le_one_right ρ.property.1.le δ.property.2)
      simpa only [dist_eq_norm] using (mem_ball.mp hz).le
    refine (unfreeze_output I L (n+1) a z hin (w z) hb).trans_eq ?_
    unfold bound M'
    ring

end AD470.WeightedHigherLift
