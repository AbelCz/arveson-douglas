import AD470.FixedComplex
import AD470.OrdinaryBallFrame

/-! Ordinary-ball frames with the very cutoff used by the next differential
in the fixed polynomial complex. -/

noncomputable section
open scoped BigOperators Matrix
namespace AD470.FixedBallCutoff
open FixedComplex LocalKernel

/-- Every polynomial matrix with the dimensions and degree bound of P admits
a bounded ordinary-ball frame of degree at most the already fixed nextDegree P.
The count, norm bounds, and output radius precede the choice of that matrix. -/
theorem uniform {k : ℕ} (P : Differential k) :
    ∃ N : ℕ, ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ ∃ δ : Radius,
      ∀ A : Matrix (Fin P.target) (Fin P.source) (Poly k),
        (∀ i j, (A i j).totalDegree ≤ P.degree) →
        Nonempty (OrdinaryBallFrame.Frame A δ (nextDegree P) N K C
          (BallInput.Sections A) (fun H i => (H.val i).val)) := by
  cases k with
  | zero =>
    obtain ⟨_,N,K,C,hK,hC,δ,F⟩ := OrdinaryBallFrame.uniform 0 P.degree P.target P.source
    refine ⟨N,K,C,hK,hC,δ,?_⟩
    intro A hA
    obtain ⟨G⟩ := F A hA
    refine ⟨{G with degree := ?_}⟩
    intro i j
    obtain ⟨v,hv⟩ := (MvPolynomial.isEmptyRingEquiv ℂ (Fin 0)).symm.surjective (G.P i j)
    rw [← hv,MvPolynomial.isEmptyRingEquiv_symm_apply,MvPolynomial.totalDegree_C]
    exact Nat.zero_le _
  | succ k =>
    let σ := OrdinaryBallFrame.samplingRadius (Nat.succ_pos k)
    obtain ⟨N,C,hC,r,hF⟩ := cutoff_works P
    refine ⟨N,Real.sqrt ((nextDegree P).factorial : ℝ)*σ.val⁻¹^(nextDegree P)*C,
      C*(P.source*(2:ℝ)^(k+1)),?_,by positivity,OrdinaryBallFrame.productRadius σ r,?_⟩
    · exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (pow_nonneg (inv_nonneg.mpr σ.property.1.le) _)) hC
    · intro A hA
      obtain ⟨F⟩ := BallFrame.of_wiener σ A
        (hF (A.map (BallFrame.scalePoly _ (σ.val : ℂ)))
          (fun i j => (BallFrame.scale_degree _ (A i j)).trans (hA i j)))
      exact OrdinaryBallFrame.from_sample F hC _ (BallInput.sample (Nat.succ_pos k) A)
        (fun H _ hM => BallInput.sample_bound (Nat.succ_pos k) A H hM)
        (BallInput.sample_value (Nat.succ_pos k) A)

/-- In the original coordinates each output polynomial column of this
ordinary-ball frame belongs to the next fixed polynomial space. -/
theorem next_represents_column {k : ℕ} (P : Differential k) {δ : Radius}
    {N : ℕ} {K C : ℝ} (F : OrdinaryBallFrame.Frame P.matrix δ (nextDegree P) N K C
      (BallInput.Sections P.matrix) (fun H i => (H.val i).val)) (j : Fin F.n) :
    ∃ u : Fin (nextAt P (nextDegree P)).source → ℂ,
      ∀ i, ∑ a, u a • (nextAt P (nextDegree P)).matrix i a = F.P i j := by
  apply next_represents P (nextDegree P) (fun i => F.P i j) _ (fun i => F.degree i j)
  funext i
  exact congrFun (congrFun F.kernel i) j

end AD470.FixedBallCutoff
