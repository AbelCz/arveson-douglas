import AD470.LocalKernel
import Mathlib.Algebra.BigOperators.Fin

/-! Combine two finite families of polynomial columns, together with their linear coefficient choices. -/

noncomputable section
open scoped BigOperators Matrix
namespace AD470.FrameJoin
open LocalKernel PowerSeriesWiener

variable {k s b n₁ n₂ : ℕ}

/-- Horizontal concatenation of two matrices in the usual order on Fin (n₁+n₂). -/
def join {R : Type*} (P : Matrix (Fin s) (Fin n₁) R) (Q : Matrix (Fin s) (Fin n₂) R) :
    Matrix (Fin s) (Fin (n₁+n₂)) R :=
  fun i => Fin.append (P i) (Q i)

theorem mul_join {R : Type*} [Semiring R] (A : Matrix (Fin b) (Fin s) R)
    (P : Matrix (Fin s) (Fin n₁) R) (Q : Matrix (Fin s) (Fin n₂) R) :
    A * join P Q = join (A*P) (A*Q) := by
  funext i a
  refine Fin.addCases (fun l => ?_) (fun r => ?_) a <;>
    simp [join, Matrix.mul_apply]

theorem join_kernel {R : Type*} [Semiring R] (A : Matrix (Fin b) (Fin s) R)
    (P : Matrix (Fin s) (Fin n₁) R) (Q : Matrix (Fin s) (Fin n₂) R)
    (hP : A*P=0) (hQ : A*Q=0) : A * join P Q = 0 := by
  rw [mul_join, hP, hQ]
  funext i a
  refine Fin.addCases (fun l => ?_) (fun r => ?_) a <;> simp [join]

theorem map_join {R S : Type*} (f : R → S)
    (P : Matrix (Fin s) (Fin n₁) R) (Q : Matrix (Fin s) (Fin n₂) R) :
    (join P Q).map f = join (P.map f) (Q.map f) := by
  funext i a
  refine Fin.addCases (fun l => ?_) (fun r => ?_) a <;> simp [join]

theorem join_mulVec {R : Type*} [Semiring R]
    (P : Matrix (Fin s) (Fin n₁) R) (Q : Matrix (Fin s) (Fin n₂) R)
    (x : Fin n₁ → R) (y : Fin n₂ → R) :
    (join P Q).mulVec (Fin.append x y) = P.mulVec x + Q.mulVec y := by
  funext i
  simp only [Matrix.mulVec, dotProduct, join, Pi.add_apply, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right]

theorem join_degree {L : ℕ} (P : Matrix (Fin s) (Fin n₁) (Poly k))
    (Q : Matrix (Fin s) (Fin n₂) (Poly k)) (hP : ∀ i l, (P i l).totalDegree ≤ L)
    (hQ : ∀ i r, (Q i r).totalDegree ≤ L) (i : Fin s) (a : Fin (n₁+n₂)) :
    (join P Q i a).totalDegree ≤ L := by
  refine Fin.addCases (fun l => ?_) (fun r => ?_) a
  · simpa only [join, Fin.append_left] using hP i l
  · simpa only [join, Fin.append_right] using hQ i r

theorem join_columnSize {C : ℝ} (P : Matrix (Fin s) (Fin n₁) (Poly k))
    (Q : Matrix (Fin s) (Fin n₂) (Poly k))
    (hP : ∀ l, polynomialColumnSize (fun i => P i l) ≤ C)
    (hQ : ∀ r, polynomialColumnSize (fun i => Q i r) ≤ C) (a : Fin (n₁+n₂)) :
    polynomialColumnSize (fun i => join P Q i a) ≤ C := by
  refine Fin.addCases (fun l => ?_) (fun r => ?_) a
  · simpa only [join, Fin.append_left] using hP l
  · simpa only [join, Fin.append_right] using hQ r

theorem append_size (x : Fin n₁ → Taylor k) (y : Fin n₂ → Taylor k) :
    vectorSize (Fin.append x y) = vectorSize x + vectorSize y := by
  simp only [vectorSize, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

def appendLinear {E F : Type*} [AddCommMonoid E] [Module ℂ E] [AddCommMonoid F] [Module ℂ F]
    (T₁ : E →ₗ[ℂ] (Fin n₁ → F)) (T₂ : E →ₗ[ℂ] (Fin n₂ → F)) :
    E →ₗ[ℂ] (Fin (n₁+n₂) → F) where
  toFun H := Fin.append (T₁ H) (T₂ H)
  map_add' H K := by
    funext a
    refine Fin.addCases (fun l => ?_) (fun r => ?_) a <;> simp
  map_smul' z H := by
    funext a
    refine Fin.addCases (fun l => ?_) (fun r => ?_) a <;> simp

/-- The two polynomial families and operators may share the input kernel
    and make complementary contributions to reconstructing its restriction. -/
theorem hasFrame_of_two (A : Matrix (Fin b) (Fin s) (Poly k))
    (P : Matrix (Fin s) (Fin n₁) (Poly k)) (Q : Matrix (Fin s) (Fin n₂) (Poly k))
    {L N : ℕ} {C C₁ C₂ : ℝ} (r : Radius) (hN : n₁+n₂ ≤ N) (hC : C₁+C₂ ≤ C)
    (hP : A*P=0) (hQ : A*Q=0) (dP : ∀ i l, (P i l).totalDegree ≤ L)
    (dQ : ∀ i t, (Q i t).totalDegree ≤ L)
    (cP : ∀ l, polynomialColumnSize (fun i => P i l) ≤ C)
    (cQ : ∀ t, polynomialColumnSize (fun i => Q i t) ≤ C)
    (T₁ : Inputs A →ₗ[ℂ] (Fin n₁ → Taylor k)) (T₂ : Inputs A →ₗ[ℂ] (Fin n₂ → Taylor k))
    (c₁ : ∀ H, vectorSize (T₁ H) ≤ C₁ * vectorSize H.val)
    (c₂ : ∀ H, vectorSize (T₂ H) ≤ C₂ * vectorSize H.val)
    (hsolve : ∀ H : Inputs A,
      (P.map ((restrictHom k r).comp (ofPolynomial _))).mulVec (T₁ H) +
      (Q.map ((restrictHom k r).comp (ofPolynomial _))).mulVec (T₂ H) = restriction r ∘ H.val) :
    HasFrame A L N C r := by
  refine ⟨n₁+n₂, hN, join P Q, join_kernel A P Q hP hQ, join_degree P Q dP dQ,
    join_columnSize P Q cP cQ, appendLinear T₁ T₂, ?_⟩
  intro H
  constructor
  · change vectorSize (Fin.append (T₁ H) (T₂ H)) ≤ _
    rw [append_size]
    have hnon : 0 ≤ vectorSize H.val := Finset.sum_nonneg fun _ _ => tsum_nonneg fun _ => norm_nonneg _
    simpa only [add_mul] using (add_le_add (c₁ H) (c₂ H)).trans
      (by simpa only [add_mul] using mul_le_mul_of_nonneg_right hC hnon)
  · change ((join P Q).map _).mulVec (Fin.append (T₁ H) (T₂ H)) = _
    rw [map_join, join_mulVec, hsolve H]

end AD470.FrameJoin
