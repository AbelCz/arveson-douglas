import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp

/-!
The domain represents a space of vector polynomials with its coefficient norm.
At node i, the map eval i is evaluation and cut i records q scalar measurements.
The estimates use the dimension of that joint measurement space and a lower
sampling inequality. One node works for every choice of measurements at that
node. Successive inner-product measurements give orthogonal large values for
normalized polynomial columns without a singular-value decomposition.

To specialize these results to the manuscript one must identify the factorial
coefficient norm and show that evaluation on the simplex grid is injective
on the bounded-degree scalar polynomials. Selecting coordinate rows via the
Cauchy–Binet identity also lies outside this file.
-/

namespace AD470.Sampling

open scoped BigOperators InnerProductSpace
open Module

variable {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Unisolvent evaluation on a fixed finite-dimensional ambient space supplies
a positive sampling constant. Its restriction to any normed subspace retains
the very same constant. -/
theorem sampling_bound_of_injective [FiniteDimensional ℂ E] {D : ℕ} (eval : Fin D → E →ₗ[ℂ] V)
    (hinj : Function.Injective (LinearMap.pi eval)) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ w : E, μ ^ 2 * ‖w‖ ^ 2 ≤ ∑ i, ‖eval i w‖ ^ 2 := by
  classical
  let T : E →ₗ[ℂ] (Fin D → V) := LinearMap.pi eval
  obtain ⟨K, hK, hanti⟩ := T.injective_iff_antilipschitz.mp hinj
  have hK' : 0 < (K : ℝ) := hK
  refine ⟨(K : ℝ)⁻¹, inv_pos.mpr hK', ?_⟩
  intro w
  have hnorm : ‖w‖ ≤ (K : ℝ) * ‖T w‖ := by
    simpa using hanti.le_mul_dist w 0
  have hsum : 0 ≤ ∑ i, ‖eval i w‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmax : ‖T w‖ ≤ Real.sqrt (∑ i, ‖eval i w‖ ^ 2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    apply (Real.le_sqrt (norm_nonneg _) hsum).mpr
    change ‖eval i w‖ ^ 2 ≤ ∑ j, ‖eval j w‖ ^ 2
    exact Finset.single_le_sum (fun (j : Fin D) _ => sq_nonneg ‖eval j w‖) (Finset.mem_univ i)
  have hl : (K : ℝ)⁻¹ * ‖w‖ ≤ Real.sqrt (∑ i, ‖eval i w‖ ^ 2) := by
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ hK').mpr
    exact hnorm.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hmax hK'.le)
  rw [← mul_pow]
  exact (Real.le_sqrt (mul_nonneg (inv_nonneg.mpr hK'.le) (norm_nonneg w)) hsum).mp hl

/-- A scalar sampling bound extends with the same constant to a space of
vectors whose coefficient and evaluation norms are Hilbert direct-sum norms.
The coordinate maps may already be restricted to a space of syzygies. -/
theorem sampling_bound_from_scalar_coordinates {D s : ℕ} {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    (scalar : Fin D → P →ₗ[ℂ] ℂ) (coord : Fin s → E →ₗ[ℂ] P)
    (eval : Fin D → E →ₗ[ℂ] V) (μ : ℝ)
    (hsample : ∀ f : P, μ ^ 2 * ‖f‖ ^ 2 ≤ ∑ i, ‖scalar i f‖ ^ 2)
    (hcoeff : ∀ w : E, ‖w‖ ^ 2 = ∑ a, ‖coord a w‖ ^ 2)
    (hvalue : ∀ i (w : E), ‖eval i w‖ ^ 2 = ∑ a, ‖scalar i (coord a w)‖ ^ 2) :
    ∀ w : E, μ ^ 2 * ‖w‖ ^ 2 ≤ ∑ i, ‖eval i w‖ ^ 2 := by
  intro w
  calc
    μ ^ 2 * ‖w‖ ^ 2 = ∑ a, μ ^ 2 * ‖coord a w‖ ^ 2 := by
      rw [hcoeff, Finset.mul_sum]
    _ ≤ ∑ a, ∑ i, ‖scalar i (coord a w)‖ ^ 2 :=
      Finset.sum_le_sum fun a _ => hsample (coord a w)
    _ = ∑ i, ∑ a, ‖scalar i (coord a w)‖ ^ 2 := Finset.sum_comm
    _ = ∑ i, ‖eval i w‖ ^ 2 := Finset.sum_congr rfl fun i _ => (hvalue i w).symm

/-- With more domain dimensions than scalar measurements, their joint kernel
contains a unit vector. -/
theorem exists_unit_in_common_kernel {D q : ℕ}
    (tests : Fin D → E →ₗ[ℂ] (Fin q → ℂ))
    (hdim : D * q < finrank ℂ E) :
    ∃ w : E, ‖w‖ = 1 ∧ ∀ i, tests i w = 0 := by
  classical
  let T : E →ₗ[ℂ] (Fin D → Fin q → ℂ) := LinearMap.pi tests
  have hnot : ¬ Function.Injective T := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    have hsize : finrank ℂ (Fin D → Fin q → ℂ) = D * q := by
      simp [Module.finrank_pi_fintype]
    rw [hsize] at hle
    exact (not_le_of_gt hdim) hle
  have hex : ∃ x : E, x ≠ 0 ∧ T x = 0 := by
    by_contra! h
    apply hnot
    intro a b hab
    by_contra hne
    exact h (a - b) (sub_ne_zero.mpr hne) (by simp [hab])
  obtain ⟨x, hx, hTx⟩ := hex
  let w := ((‖x‖ : ℂ)⁻¹) • x
  refine ⟨w, ?_, ?_⟩
  · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    simp [w, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg x), hnx]
  · have hTw : T w = 0 := by simp [w, hTx]
    intro i
    exact congrFun hTw i

/-- A simultaneous choice of q linear observations of each evaluation leaves
a unit vector in the common kernel whose value is large at some node. -/
theorem exists_large_evaluation_in_common_kernel {D q : ℕ}
    (hD : 0 < D) (hdim : D * q < finrank ℂ E)
    (eval : Fin D → E →ₗ[ℂ] V) (cut : Fin D → V →ₗ[ℂ] (Fin q → ℂ))
    (μ : ℝ) (hμ : 0 < μ)
    (hsample : ∀ w : E, μ ^ 2 * ‖w‖ ^ 2 ≤ ∑ i, ‖eval i w‖ ^ 2) :
    ∃ (w : E) (i : Fin D), ‖w‖ = 1 ∧
      (∀ j, cut j (eval j w) = 0) ∧ μ / Real.sqrt D ≤ ‖eval i w‖ := by
  classical
  obtain ⟨w, hw, hcut⟩ := exists_unit_in_common_kernel
    (fun i => (cut i).comp (eval i)) hdim
  have hlarge : ∃ i : Fin D, μ / Real.sqrt D ≤ ‖eval i w‖ := by
    by_contra! hsmall
    have hdpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
    have htpos : 0 < μ / Real.sqrt D := div_pos hμ (Real.sqrt_pos.2 hdpos)
    have hterm (i : Fin D) : ‖eval i w‖ ^ 2 < (μ / Real.sqrt D) ^ 2 := by
      exact (sq_lt_sq₀ (norm_nonneg _) htpos.le).mpr (hsmall i)
    have hsum : (∑ i : Fin D, ‖eval i w‖ ^ 2) <
        ∑ _i : Fin D, (μ / Real.sqrt D) ^ 2 :=
      Finset.sum_lt_sum (fun i _ => (hterm i).le)
        ⟨⟨0, hD⟩, Finset.mem_univ _, hterm _⟩
    have hconst : (∑ _i : Fin D, (μ / Real.sqrt D) ^ 2) = μ ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        div_pow, Real.sq_sqrt hdpos.le]
      field_simp [ne_of_gt hdpos]
    have hlower : μ ^ 2 ≤ ∑ i, ‖eval i w‖ ^ 2 := by simpa [hw] using hsample w
    exact (not_lt_of_ge hlower) (hsum.trans_eq hconst)
  obtain ⟨i, hi⟩ := hlarge
  exact ⟨w, i, hw, hcut, hi⟩

/-- There is one node for which every q-coordinate measurement leaves a unit
vector with the stated lower evaluation bound. In the Hilbert setting this
is the variational interface for the (q+1)-st singular value. -/
theorem exists_node_for_all_measurements {D q : ℕ}
    (hD : 0 < D) (hdim : D * q < finrank ℂ E)
    (eval : Fin D → E →ₗ[ℂ] V) (μ : ℝ) (hμ : 0 < μ)
    (hsample : ∀ w : E, μ ^ 2 * ‖w‖ ^ 2 ≤ ∑ i, ‖eval i w‖ ^ 2) :
    ∃ i : Fin D, ∀ cut : V →ₗ[ℂ] (Fin q → ℂ),
      ∃ w : E, ‖w‖ = 1 ∧ cut (eval i w) = 0 ∧ μ / Real.sqrt D ≤ ‖eval i w‖ := by
  classical
  by_contra! h
  choose cut hbad using h
  obtain ⟨w, i, hw, hcut, hi⟩ :=
    exists_large_evaluation_in_common_kernel hD hdim eval cut μ hμ hsample
  exact (not_lt_of_ge hi) (hbad i w hw (hcut i))

/-- The single-node variational condition constructs normalized columns with
orthogonal large values. Orthogonality is only imposed on the values, as
required for the Gram determinant used to select coordinate rows. -/
theorem orthogonal_columns_of_measurements {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] {q : ℕ}
    (ev : E →ₗ[ℂ] W) (τ : ℝ)
    (hmeas : ∀ cut : W →ₗ[ℂ] (Fin q → ℂ),
      ∃ w : E, ‖w‖ = 1 ∧ cut (ev w) = 0 ∧ τ ≤ ‖ev w‖) :
    ∃ cols : Fin (q + 1) → E,
      (∀ a, ‖cols a‖ = 1 ∧ τ ≤ ‖ev (cols a)‖) ∧
      (∀ a b, a ≠ b → ⟪ev (cols a), ev (cols b)⟫_ℂ = 0) := by
  classical
  suffices h : ∀ r ≤ q + 1, ∃ cols : Fin r → E,
      (∀ a, ‖cols a‖ = 1 ∧ τ ≤ ‖ev (cols a)‖) ∧
      (∀ a b, a ≠ b → ⟪ev (cols a), ev (cols b)⟫_ℂ = 0) from h _ le_rfl
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
  | succ r ih =>
    intro hr
    have hrq : r ≤ q := Nat.le_of_succ_le_succ hr
    obtain ⟨cols, hcols, hpair⟩ := ih (hrq.trans (Nat.le_succ _))
    let cut : W →ₗ[ℂ] (Fin q → ℂ) := LinearMap.pi fun j =>
      if hj : j.val < r then innerₛₗ ℂ (ev (cols ⟨j.val, hj⟩)) else 0
    obtain ⟨w, hw, hz, ht⟩ := hmeas cut
    have horth (j : Fin r) : ⟪ev (cols j), ev w⟫_ℂ = 0 := by
      have hj := congrFun hz (⟨j.val, j.isLt.trans_le hrq⟩ : Fin q)
      simpa [cut, j.isLt, innerₛₗ_apply] using hj
    refine ⟨Fin.cons w cols, ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_)
      · simpa using And.intro hw ht
      · simpa using hcols j
    · refine Fin.cases ?_ (fun i => ?_)
      · refine Fin.cases ?_ (fun j _ => ?_)
        · exact fun h => (h rfl).elim
        · simpa using (inner_eq_zero_symm.mpr (horth j))
      · refine Fin.cases ?_ (fun j h => ?_)
        · intro _
          simpa using horth i
        · simpa using hpair i j (fun heq => h (congrArg Fin.succ heq))

/-- A fixed lower sampling constant and the strict dimension count give one
node and q+1 unit columns with mutually orthogonal large values there. -/
theorem sampled_orthogonal_columns {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] {D q : ℕ}
    (hD : 0 < D) (hdim : D * q < finrank ℂ E)
    (eval : Fin D → E →ₗ[ℂ] W) (μ : ℝ) (hμ : 0 < μ)
    (hsample : ∀ w : E, μ ^ 2 * ‖w‖ ^ 2 ≤ ∑ i, ‖eval i w‖ ^ 2) :
    ∃ (i : Fin D) (cols : Fin (q + 1) → E),
      (∀ a, ‖cols a‖ = 1 ∧ μ / Real.sqrt D ≤ ‖eval i (cols a)‖) ∧
      (∀ a b, a ≠ b → ⟪eval i (cols a), eval i (cols b)⟫_ℂ = 0) := by
  obtain ⟨i, hi⟩ := exists_node_for_all_measurements hD hdim eval μ hμ hsample
  exact ⟨i, orthogonal_columns_of_measurements (eval i) _ hi⟩

end AD470.Sampling
