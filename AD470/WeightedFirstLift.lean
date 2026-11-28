import AD470.BallGraphLift
import AD470.GaussianTwist

/-! First local polynomial-image lift in the moving Gaussian norm on arbitrary balls. -/

noncomputable section
open scoped BigOperators Matrix
open Metric
namespace AD470.WeightedFirstLift
open GaussianTwist FixedComplex
open LocalKernel (Radius)

/-- The scalar input's Gaussian half-density becomes a uniform Euclidean
bound after multiplying by the holomorphic twist centered at a. -/
theorem scalar_freeze {k : ℕ} (a z : E k) {ρ M : ℝ} (hz : ‖z-a‖ ≤ ρ) (w : ℂ)
    (hw : ‖w‖*half z ≤ M) : ‖twist a z*w‖ ≤ Real.exp (ρ^2/2)*M := by
  have hM : 0 ≤ M := (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans hw
  have he : ‖twist a z*w‖*half (z-a) ≤ M := by
    rw [norm_mul,mul_right_comm,half_identity,mul_comm]
    exact hw
  have hi : ‖twist a z*w‖ ≤ M/half (z-a) :=
    (le_div_iff₀ (show 0 < half (z-a) from Real.exp_pos _)).mpr he
  have hinv : (half (z-a))⁻¹ = Real.exp (‖z-a‖^2/2) := by
    rw [half,← Real.exp_neg]; congr 1; ring
  rw [div_eq_mul_inv,hinv] at hi
  rw [mul_comm _ M]
  refine hi.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM)
  exact div_le_div_of_nonneg_right (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hz) |>.mpr hz) (by norm_num)

/-- For the scalar image differential, fix a degree cutoff and radius
ratio before the generating row. At each input radius one constant works
for every center, preimage and section, with the Gaussian half-density
and the fiber norm both evaluated at the physical output point. -/
theorem uniform (k m s : ℕ) :
    ∃ L : ℕ, m ≤ L ∧ ∃ η : Radius, ∀ ρ : Radius, ∃ K : ℝ, 0 ≤ K ∧
      ∀ (A : Fin s → Poly k), (∀ j, (A j).totalDegree ≤ m) →
      let I := Ideal.span (Set.range A)
      let P := first I L
      ∀ (a : E k) (F : E k → ℂ) (M : ℝ), DifferentiableOn ℂ F (ball a ρ.val) →
        (∀ z ∈ ball a ρ.val, ‖F z‖*half z ≤ M) →
        (∃ f : Fin s → E k → ℂ, (∀ j, DifferentiableOn ℂ (f j) (ball a ρ.val)) ∧
          ∀ z ∈ ball a ρ.val, ∑ j, MvPolynomial.eval (fun i => z i) (A j)*f j z = F z) →
        ∃ v : E k → (Fin P.source → ℂ), DifferentiableOn ℂ v (ball a (ρ.val*η.val)) ∧
          ∀ z ∈ ball a (ρ.val*η.val),
            ((P.matrix.map (MvPolynomial.eval (fun i => z i))).mulVec (v z)) 0 = F z ∧
            fiber I L 0 z (v z)*half z ≤ K*M := by
  obtain ⟨L,hL,C,hC,r,h⟩ := BallGraphLift.fixed_lift k m s
  refine ⟨L,hL,BallGraphLift.half r,?_⟩
  intro ρ
  let U := (ρ.val/2)⁻¹^L*C
  have hU : 0 ≤ U := mul_nonneg (pow_nonneg (inv_nonneg.mpr (half_pos ρ.property.1).le) _) hC
  let J := factor (⊥ : Ideal (Poly k)) L 0 ρ.val
  have hJ : 0 ≤ J := factor_nonneg _ _ _ ρ.property.1.le
  refine ⟨J*U*Real.exp (ρ.val^2/2),mul_nonneg (mul_nonneg hJ hU) (Real.exp_pos _).le,?_⟩
  intro A hA
  dsimp only
  intro a F M hF hbound hpre
  let I := Ideal.span (Set.range A)
  have hm : 0 ≤ M := (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans
    (hbound a (mem_ball_self ρ.property.1))
  let T (z : E k) := twist a z*F z
  have ht : DifferentiableOn ℂ T (ball a ρ.val) := (twist_holomorphic a).differentiableOn.mul hF
  have hb z (hz : z ∈ ball a ρ.val) : ‖T z‖ ≤ Real.exp (ρ.val^2/2)*M :=
    scalar_freeze a z (by simpa only [mem_ball,dist_eq_norm] using hz.le) (F z) (hbound z hz)
  obtain ⟨f,hf,he⟩ := hpre
  have hp : ∃ ft : Fin s → E k → ℂ, (∀ j, DifferentiableOn ℂ (ft j) (ball a ρ.val)) ∧
      ∀ z ∈ ball a ρ.val, ∑ j, MvPolynomial.eval (fun i => z i) (A j)*ft j z = T z := by
    refine ⟨fun j z => twist a z * f j z, fun j => (twist_holomorphic a).differentiableOn.mul (hf j),?_⟩
    intro z hz
    change _ = twist a z * F z
    rw [← he z hz,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨v,hv,hs⟩ := h A hA a ρ T (Real.exp (ρ.val^2/2)*M)
    (mul_nonneg (Real.exp_pos _).le hm) ht hb hp
  have hrad : ρ.val*(BallGraphLift.half r).val = (ρ.val/2)*r.val := by
    change ρ.val*(r.val/2) = _
    ring
  rw [hrad]
  refine ⟨fun z => (twist a z)⁻¹ • v z,(inverse_holomorphic a).differentiableOn.smul hv,?_⟩
  intro z hz
  obtain ⟨hev,hn⟩ := hs z hz
  constructor
  · rw [Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,hev]
    change (twist a z)⁻¹ * (twist a z * F z) = F z
    rw [← mul_assoc,inv_mul_cancel₀ (twist_ne a z),one_mul]
  · have hdist : ‖z-a‖ ≤ ρ.val :=
      (show ‖z-a‖ < (ρ.val/2)*r.val by simpa only [mem_ball,dist_eq_norm] using hz).le.trans
        ((mul_le_of_le_one_right (half_pos ρ.property.1).le r.property.2).trans (half_le_self ρ.property.1.le))
    refine (unfreeze_output I L 0 a z hdist (v z) hn).trans_eq ?_
    change J*(U*(Real.exp (ρ.val^2/2)*M)) = J*U*Real.exp (ρ.val^2/2)*M
    ring

end AD470.WeightedFirstLift
