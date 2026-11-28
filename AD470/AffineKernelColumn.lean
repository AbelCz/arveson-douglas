import AD470.AffineLift
import AD470.JetEmbedding

/-! Pull an arbitrary polynomial kernel column out of normalized ball and
fiber coordinates and express it in the fixed next space. -/
noncomputable section
open scoped BigOperators Matrix
namespace AD470.AffineKernelColumn
open AffineLift JetTransport FixedComplex
open BallFrame (scalePoly)
open LocalKernel (Radius)
open MvPolynomial (C)

variable {k s t : ℕ}

theorem pull_constant (a : Fin k → ℂ) (σ : Radius) (c : ℂ) :
    pull a σ (C c) = C c := by
  apply MvPolynomial.funext
  intro z
  change MvPolynomial.eval z (scalePoly k _ (translate a (C c))) = _
  simp [BallFrame.scale_eval,JetTransport.eval_translate]

theorem scale_monomial (z : ℂ) (α : Fin k →₀ ℕ) (c : ℂ) :
    scalePoly k z (MvPolynomial.monomial α c) =
      MvPolynomial.monomial α (z^(∑ i, α i) * c) := by
  apply MvPolynomial.funext
  intro x
  simp only [BallFrame.scale_eval,MvPolynomial.eval_monomial,Pi.smul_apply,smul_eq_mul,mul_pow,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [Finsupp.prod_fintype _ _ (fun i => by simp),Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  ring

theorem scale_coeff (z : ℂ) (p : Poly k) (α : Fin k →₀ ℕ) :
    (scalePoly k z p).coeff α = z^(∑ i, α i) * p.coeff α := by
  classical
  conv_lhs => rw [p.as_sum,map_sum]
  simp only [scale_monomial,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
  by_cases h : α ∈ p.support
  · simp [h,eq_comm]
  · simp [h,MvPolynomial.not_mem_support_iff.mp h]

def rowInChart (a : Fin k → ℂ) (σ : Radius) (P : Differential k)
    (B : Matrix (Fin P.source) (Fin t) ℂ) : Matrix (Fin P.target) (Fin t) (Poly k) :=
  (P.matrix.map (pull a σ)) * B.map (C : ℂ →+* Poly k)

def column (a : Fin k → ℂ) (σ : Radius) (B : Matrix (Fin s) (Fin t) ℂ)
    (q : Fin t → Poly k) : Fin s → Poly k :=
  fun i => ∑ l, C (B i l) * undo a σ (q l)

theorem chart_degree (a : Fin k → ℂ) (σ : Radius) (P : Differential k)
    (B : Matrix (Fin P.source) (Fin t) ℂ) (i j) :
    (rowInChart a σ P B i j).totalDegree ≤ P.degree := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro l _
  exact (MvPolynomial.totalDegree_mul _ _).trans (by
    simpa only [Matrix.map_apply,MvPolynomial.totalDegree_C,add_zero]
      using (pull_degree a σ (P.matrix i l)).trans (P.bounded i l))

theorem column_degree (a : Fin k → ℂ) (σ : Radius) (B : Matrix (Fin s) (Fin t) ℂ)
    (q : Fin t → Poly k) {L : ℕ} (h : ∀ i, (q i).totalDegree ≤ L) (i) :
    (column a σ B q i).totalDegree ≤ L := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j _
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using (undo_degree a σ (q j)).trans (h j))

theorem column_pull (a : Fin k → ℂ) (σ : Radius) (B : Matrix (Fin s) (Fin t) ℂ)
    (q : Fin t → Poly k) (i) :
    pull a σ (column a σ B q i) = ((B.map (C : ℂ →+* Poly k)).mulVec q) i := by
  simp [column,Matrix.mulVec,dotProduct,pull_constant,pull_undo]

theorem column_kernel (a : Fin k → ℂ) (σ : Radius) (P : Differential k)
    (B : Matrix (Fin P.source) (Fin t) ℂ) (q : Fin t → Poly k)
    (h : (rowInChart a σ P B).mulVec q = 0) :
    P.matrix.mulVec (column a σ B q) = 0 := by
  funext i
  have h1 := (pull a σ).map_mulVec P.matrix (column a σ B q) i
  have hc : (pull a σ) ∘ column a σ B q = (B.map (C : ℂ →+* Poly k)).mulVec q := funext (fun l => column_pull a σ B q l)
  rw [hc,Matrix.mulVec_mulVec] at h1
  change pull a σ _ = ((rowInChart a σ P B).mulVec q) i at h1
  rw [h] at h1
  have h2 := congrArg (undo a σ) h1
  simpa only [undo_pull,Pi.zero_apply,map_zero] using h2

theorem fixed_coordinates (a : Fin k → ℂ) (σ : Radius) (P : Differential k)
    (B : Matrix (Fin P.source) (Fin t) ℂ) (q : Fin t → Poly k) {L : ℕ}
    (hk : (rowInChart a σ P B).mulVec q = 0) (hd : ∀ j, (q j).totalDegree ≤ L) :
    ∃ u, combination (nextAt P L) u = column a σ B q := by
  obtain ⟨u,hu⟩ := next_represents P L _ (column_kernel a σ P B q hk) (column_degree a σ B q hd)
  exact ⟨u,funext hu⟩

theorem frozen_coefficient (a : Fin k → ℂ) (σ : Radius) (B : Matrix (Fin s) (Fin t) ℂ)
    (q : Fin t → Poly k) (α : Fin k →₀ ℕ) (i) :
    (translate a (column a σ B q i)).coeff α =
      (σ.val : ℂ)⁻¹^(∑ j, α j) * (B.mulVec (fun l => (q l).coeff α)) i := by
  have hc (c : ℂ) : translate a (C c) = C c := by simp [JetTransport.translate]
  simp only [column,map_sum,map_mul,hc,frozen_undo,MvPolynomial.coeff_sum,
    MvPolynomial.coeff_C_mul,scale_coeff,Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

end AD470.AffineKernelColumn
