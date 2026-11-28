import AD470.Sampling
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace AD470.SamplingMinor

open scoped BigOperators Matrix InnerProductSpace
open Finset

/-- A choice of h of the s ambient coordinate rows. -/
abbrev RowSet (s h : ℕ) := {S : Finset (Fin s) // S.card = h}

/-- Increasing enumeration of the selected rows. -/
noncomputable def rows {s h : ℕ} (S : RowSet s h) : Fin h ↪o Fin s :=
  S.1.orderEmbOfFin S.2

theorem card_rowSet (s h : ℕ) : Fintype.card (RowSet s h) = s.choose h := by
  classical
  let e : RowSet s h ≃ ↥((univ : Finset (Fin s)).powersetCard h) :=
    Equiv.subtypeEquivRight (fun S => by simp)
  calc
    _ = Fintype.card ↥((univ : Finset (Fin s)).powersetCard h) := Fintype.card_congr e
    _ = _ := by simp [Finset.card_powersetCard]

private theorem det_mul_expansion {R : Type*} [CommRing R] {h s : ℕ}
    (A : Matrix (Fin h) (Fin s) R) (B : Matrix (Fin s) (Fin h) R) :
    (A * B).det = ∑ f : Fin h → Fin s,
      (A.submatrix id f).det * ∏ i, B (f i) i := by
  classical
  simp only [Matrix.det_apply', Matrix.mul_apply, prod_univ_sum, mul_sum,
    Fintype.piFinset_univ, Matrix.submatrix_apply, id_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by rw [Finset.prod_mul_distrib, mul_assoc]

private theorem group_by_rows {M : Type*} [AddCommMonoid M] {s h : ℕ}
    (F : (Fin h → Fin s) → M) (hz : ∀ f, ¬ Function.Injective f → F f = 0) :
    ∑ f, F f = ∑ S : RowSet s h, ∑ g : Fin h → Fin h, F (rows S ∘ g) := by
  classical
  have hinner (S : RowSet s h) : (∑ g : Fin h → Fin h, F (rows S ∘ g)) =
      ∑ f, if ∀ i, f i ∈ S.1 then F f else 0 := by
    apply Fintype.sum_of_injective (fun g : Fin h → Fin h => rows S ∘ g)
    · intro g k heq
      exact funext fun i => (rows S).injective (congrFun heq i)
    · intro f hout
      apply if_neg
      intro hf
      apply hout
      refine ⟨fun i => (S.1.orderIsoOfFin S.2).symm ⟨f i, hf i⟩, ?_⟩
      funext i
      exact congrArg Subtype.val ((S.1.orderIsoOfFin S.2).apply_symm_apply ⟨f i, hf i⟩)
    · intro g
      exact (if_pos (show ∀ i, (rows S ∘ g) i ∈ S.1 from
        fun i => S.1.orderEmbOfFin_mem S.2 (g i))).symm
  simp_rw [hinner]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  by_cases hf : Function.Injective f
  · let S : RowSet s h := ⟨univ.image f, by simp [Finset.card_image_of_injective _ hf]⟩
    have hmem (i) : f i ∈ S.1 := mem_image_of_mem f (mem_univ i)
    rw [Finset.sum_eq_single S, if_pos hmem]
    · intro T _ hne
      apply if_neg
      intro ht
      apply hne
      refine Subtype.ext (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · exact Finset.image_subset_iff.mpr (fun i _ => ht i)
      · exact T.2.trans_le S.2.symm.le
    · simp
  · simp [hz f hf]

/-- Cauchy–Binet for rectangular matrices, summing over increasing row subsets. -/
theorem cauchy_binet {R : Type*} [CommRing R] {s h : ℕ}
    (A : Matrix (Fin h) (Fin s) R) (B : Matrix (Fin s) (Fin h) R) :
    (A * B).det = ∑ S : RowSet s h,
      (A.submatrix id (rows S)).det * (B.submatrix (rows S) id).det := by
  classical
  let F (f : Fin h → Fin s) := (A.submatrix id f).det * ∏ i, B (f i) i
  have hz (f) (hf : ¬ Function.Injective f) : F f = 0 := by
    simp only [Function.Injective] at hf
    push_neg at hf
    obtain ⟨i,j,heq,hne⟩ := hf
    dsimp only [F]
    rw [Matrix.det_zero_of_column_eq hne (fun k => congrArg (A k) heq), zero_mul]
  rw [det_mul_expansion A B, group_by_rows F hz]
  apply Finset.sum_congr rfl
  intro S _
  rw [← Matrix.det_mul, det_mul_expansion]
  rfl

/-- The complex Gram determinant is the sum of the squared norms of all
maximal coordinate minors. -/
theorem gram_det_eq_sum {s h : ℕ} (B : Matrix (Fin s) (Fin h) ℂ) :
    (Bᴴ * B).det = ((∑ S : RowSet s h, ‖(B.submatrix (rows S) id).det‖ ^ 2 : ℝ) : ℂ) := by
  classical
  rw [cauchy_binet, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro S _
  have hsub : Bᴴ.submatrix id (rows S) = (B.submatrix (rows S) id)ᴴ := rfl
  rw [hsub, Matrix.det_conjTranspose, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq]

/-- Coordinate matrix with Euclidean column vectors. -/
def valueMatrix {s h : ℕ} (v : Fin h → EuclideanSpace ℂ (Fin s)) : Matrix (Fin s) (Fin h) ℂ :=
  fun i j => v j i

theorem orthogonal_minor_sum {s h : ℕ} (v : Fin h → EuclideanSpace ℂ (Fin s))
    (ho : ∀ a b, a ≠ b → ⟪v a, v b⟫_ℂ = 0) :
    (∏ a, ‖v a‖ ^ 2) = ∑ S : RowSet s h, ‖((valueMatrix v).submatrix (rows S) id).det‖ ^ 2 := by
  classical
  have gram : (valueMatrix v)ᴴ * valueMatrix v = Matrix.diagonal (fun a => ((‖v a‖ ^ 2 : ℝ) : ℂ)) := by
    ext a b
    have entry : ((valueMatrix v)ᴴ * valueMatrix v) a b = ⟪v a, v b⟫_ℂ := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, valueMatrix,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [entry]
    by_cases hab : a = b
    · subst b
      simpa using (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (v a))
    · simp [Matrix.diagonal_apply, hab, ho a b hab]
  have heq := gram_det_eq_sum (valueMatrix v)
  rw [gram, Matrix.det_diagonal] at heq
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_prod] using heq

/-- Pigeonholing the Gram determinant gives the binomial denominator, with
no prior lower rank or ambient dimension assumption. -/
theorem exists_large_coordinate_minor {s h : ℕ} (v : Fin h → EuclideanSpace ℂ (Fin s))
    (τ : ℝ) (hτ : 0 < τ) (hv : ∀ a, τ ≤ ‖v a‖)
    (ho : ∀ a b, a ≠ b → ⟪v a, v b⟫_ℂ = 0) :
    ∃ S : RowSet s h,
      τ ^ h / Real.sqrt (s.choose h) ≤ ‖((valueMatrix v).submatrix (rows S) id).det‖ := by
  classical
  have heq := orthogonal_minor_sum v ho
  have hpos : 0 < ∏ a, ‖v a‖ ^ 2 := Finset.prod_pos fun a _ => pow_pos (hτ.trans_le (hv a)) _
  have hne : Nonempty (RowSet s h) := by
    by_contra hn
    haveI : IsEmpty (RowSet s h) := not_nonempty_iff.mp hn
    rw [heq] at hpos
    simp at hpos
  letI := hne
  have hcount : (0 : ℝ) < s.choose h :=
    Nat.cast_pos.mpr ((Fintype.card_pos (α := RowSet s h)).trans_eq (card_rowSet s h))
  have hlower : (τ ^ h) ^ 2 ≤ ∏ a, ‖v a‖ ^ 2 := calc
    (τ ^ h) ^ 2 = ∏ _a : Fin h, τ ^ 2 := by simp [← pow_mul, Nat.mul_comm]
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => sq_nonneg τ)
      (fun a _ => (sq_le_sq₀ hτ.le (norm_nonneg _)).mpr (hv a))
  by_contra! hbad
  have hterm (S : RowSet s h) :
       ‖((valueMatrix v).submatrix (rows S) id).det‖ ^ 2 < (τ ^ h / Real.sqrt (s.choose h)) ^ 2 :=
    (sq_lt_sq₀ (norm_nonneg _) (div_nonneg (pow_nonneg hτ.le _) (Real.sqrt_nonneg _))).mpr (hbad S)
  have hsumlt := Finset.sum_lt_sum_of_nonempty (s := (univ : Finset (RowSet s h)))
    univ_nonempty (fun S _ => hterm S)
  have hconst : (∑ _S : RowSet s h, (τ ^ h / Real.sqrt (s.choose h)) ^ 2) = (τ ^ h) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, card_rowSet, nsmul_eq_mul, div_pow,
      Real.sq_sqrt hcount.le]
    field_simp [hcount.ne']
  exact (not_lt_of_ge (hlower.trans_eq heq)) (hsumlt.trans_eq hconst)

/-- One sampling node, unit polynomial columns and a coordinate minor of
the size used in the uniform polynomial-kernel induction. -/
theorem sampled_coordinate_minor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D q s : ℕ} (hD : 0 < D) (hdim : D * q < Module.finrank ℂ E)
    (eval : Fin D → E →ₗ[ℂ] EuclideanSpace ℂ (Fin s)) (μ : ℝ) (hμ : 0 < μ)
    (hsample : ∀ w : E, μ ^ 2 * ‖w‖ ^ 2 ≤ ∑ i, ‖eval i w‖ ^ 2) :
    ∃ (i : Fin D) (cols : Fin (q+1) → E) (S : RowSet s (q+1)),
      (∀ a, ‖cols a‖ = 1) ∧
      (μ / Real.sqrt D) ^ (q+1) / Real.sqrt (s.choose (q+1)) ≤
        ‖((valueMatrix (fun a => eval i (cols a))).submatrix (rows S) id).det‖ := by
  obtain ⟨i, cols, heval, ho⟩ := AD470.Sampling.sampled_orthogonal_columns hD hdim eval μ hμ hsample
  have ht : 0 < μ / Real.sqrt D := div_pos hμ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hD))
  obtain ⟨S, hS⟩ := exists_large_coordinate_minor (fun a => eval i (cols a))
    _ ht (fun a => (heval a).2) ho
  exact ⟨i, cols, S, fun a => (heval a).1, hS⟩

end AD470.SamplingMinor
