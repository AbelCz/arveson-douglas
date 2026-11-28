import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.Analysis.InnerProductSpace.l2Space
import AD470.DAShiftAdjoint
import AD470.DAAmbient
import AD470.UniformDADefect
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Abel
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.NoetherNormalization
import AD470.DABlockShift
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finsupp.Weight
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.InnerProductSpace.Spectrum


noncomputable section
open ContinuousLinearMap
open scoped InnerProductSpace
namespace AD470.PrivateCompression
variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [InnerProductSpace ℂ G]
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]
variable (K : Submodule ℂ E) (L : Submodule ℂ F) (M : Submodule ℂ G)

def comp (T : E →L[ℂ] F) : Kᗮ →L[ℂ] Lᗮ :=
  Lᗮ.orthogonalProjection ∘L T ∘L Kᗮ.subtypeL

def cross [CompleteSpace L] (T : E →L[ℂ] F) : Kᗮ →L[ℂ] L :=
  L.orthogonalProjection ∘L T ∘L Kᗮ.subtypeL

theorem cross_adjoint [CompleteSpace L] (T : E →L[ℂ] F) (y : L) :
    adjoint (cross K L T) y = Kᗮ.orthogonalProjection (adjoint T y.val) := by
  simp only [cross,adjoint_comp,Submodule.adjoint_subtypeL,Submodule.adjoint_orthogonalProjection,comp_apply]
  rfl

theorem compression_adjoint (T : E →L[ℂ] F) (h : ∀ x ∈ K, T x ∈ L) (y : Lᗮ) :
    ↑(adjoint (comp K L T) y) = adjoint T y.val := by
  have c : adjoint T y.val ∈ Kᗮ := by
    intro x hx
    rw [adjoint_inner_right]
    exact y.property _ (h x hx)
  simp only [comp,adjoint_comp,Submodule.adjoint_subtypeL,Submodule.adjoint_orthogonalProjection,comp_apply]
  exact congrArg Subtype.val (Kᗮ.orthogonalProjection_mem_subspace_eq_self ⟨_,c⟩)

theorem commutator [CompleteSpace M] (A B : F →L[ℂ] G) (a b : E →L[ℂ] F)
    (ha : ∀ x ∈ K, a x ∈ L) (hA : ∀ x ∈ L, A x ∈ M) (y : Lᗮ) :
    adjoint (comp L M A) (comp L M B y) - comp K L b (adjoint (comp K L a) y) =
      Lᗮ.orthogonalProjection (adjoint A (B y.val) - b (adjoint a y.val)) -
        adjoint (cross L M A) (cross L M B y) := by
  rw [cross_adjoint, map_sub]
  let W := Lᗮ.orthogonalProjection ∘L adjoint A
  let z := B y.val
  have id := congrArg W (M.orthogonalProjection_add_orthogonalProjection_orthogonal z)
  rw [map_add] at id
  rw [show adjoint (comp L M A) (comp L M B y) = W (Mᗮ.orthogonalProjection z).val by
    apply Subtype.ext
    change _ = (Lᗮ.orthogonalProjection (adjoint A (comp L M B y).val)).val
    exact (congrArg Subtype.val (Lᗮ.orthogonalProjection_mem_subspace_eq_self
      (adjoint (comp L M A) (comp L M B y)))).symm.trans (by rw [compression_adjoint L M A hA])]
  change W (Mᗮ.orthogonalProjection z).val -
      Lᗮ.orthogonalProjection (b (adjoint (comp K L a) y).val) =
      W z - Lᗮ.orthogonalProjection (b (adjoint a y.val)) -
        W (M.orthogonalProjection z).val
  rw [compression_adjoint K L a ha, ← id]
  abel

#print axioms cross_adjoint
#print axioms compression_adjoint
#print axioms commutator
end AD470.PrivateCompression

namespace AD470.DAGrade
variable {d : ℕ}
theorem private_shift_invariant (I : Ideal (Poly d)) (i : Fin d) (n : ℕ)
    (x : H d n) (hx : x ∈ idealBlock I n) :
    shift i n x ∈ idealBlock I (n+1) := by
  obtain ⟨f,⟨hf,hh⟩,rfl⟩ := hx
  rw [shift_repr i n f hh]
  exact repr_mem I _ _ (I.mul_mem_left _ hf) (by simpa only [add_comm 1 n] using (MvPolynomial.isHomogeneous_X (R := ℂ) i).mul hh)

def private_graded_commutator (I : Ideal (Poly d)) (i j : Fin d) (n : ℕ)
    (y : quotientBlock I (n+1)) :=
  AD470.PrivateCompression.commutator (idealBlock I n) (idealBlock I (n+1)) (idealBlock I (n+2))
    (shift i (n+1)) (shift j (n+1)) (shift i n) (shift j n)
    (private_shift_invariant I i n) (private_shift_invariant I i (n+1)) y

#check private_graded_commutator
#print axioms private_graded_commutator
end AD470.DAGrade
noncomputable section
open MvPolynomial ContinuousLinearMap
open scoped BigOperators
namespace AD470.DAGrade
variable {d : ℕ}

private theorem sq_as_scale (n : ℕ) (f : Poly d) :
    sq n f = ∑ a ∈ f.support, scale n a ^ 2 * Complex.normSq (coeff a f) := by
  rw [sq, fockSq, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a ha
  rw [scale, Real.sq_sqrt (div_nonneg (factorialWeight_nonneg a) (Nat.cast_nonneg _))]
  ring

theorem private_shift_contract (i : Fin d) (n : ℕ) (v : H d n) :
    ‖shift i n v‖ ≤ ‖v‖ := by
  classical
  obtain ⟨f,hv⟩ := coord_surjective (d := d) n v
  change repr d n f.val = v at hv
  rw [← hv, shift_repr i n f.val f.property]
  have hm : (X i * f.val).IsHomogeneous (n+1) := by
    simpa only [add_comm 1 n] using (isHomogeneous_X (R := ℂ) i).mul f.property
  suffices h : sq (n+1) (X i * f.val) ≤ sq n f.val by
    rw [← repr_sq _ _ hm, ← repr_sq _ _ f.property] at h
    nlinarith only [h, norm_nonneg (repr d (n+1) (X i * f.val)), norm_nonneg (repr d n f.val)]
  rw [sq_as_scale, sq_as_scale, support_X_mul, Finset.sum_map]
  · apply Finset.sum_le_sum
    intro a ha
    simp only [addLeftEmbedding_apply, coeff_X_mul, scale_increment]
    have hn : a.degree = n := by
      rw [Finsupp.degree_eq_weight_one]
      exact f.property (mem_support_iff.mp ha)
    have hdeg : a i ≤ n := by
      rw [← hn, degree_eq_sum]
      exact Finset.single_le_sum (f := fun j => a j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have hb : ((a i : ℝ)+1)/((n:ℝ)+1) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).2
      rw [one_mul]
      exact_mod_cast (by omega : a i + 1 ≤ n + 1)
    exact mul_le_mul_of_nonneg_right
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hb (sq_nonneg (scale n a)))
      (Complex.normSq_nonneg _)

#print axioms private_shift_contract
end AD470.DAGrade

namespace AD470.DAGrade
open ContinuousLinearMap
variable {d : ℕ}
theorem private_back_contract (i : Fin d) (n : ℕ) (v : H d (n+1)) :
    ‖back i n v‖ ≤ ‖v‖ := by
  have h : ‖shift i n‖ ≤ 1 := (shift i n).opNorm_le_bound zero_le_one (by simpa only [one_mul] using private_shift_contract i n)
  have hb : ‖adjoint (shift i n)‖ ≤ 1 := (LinearIsometryEquiv.norm_map _ _).trans_le h
  rw [← shift_adjoint]
  have hh := mul_le_mul_of_nonneg_right hb (norm_nonneg v)
  exact ((adjoint (shift i n)).le_opNorm v).trans (by simpa only [one_mul] using hh)

theorem private_ambient_bound (i j : Fin d) (n : ℕ) (v : H d (n+1)) :
    ‖back i (n+1) (shift j (n+1) v) - shift j n (back i n v)‖ ≤
      (2 / ((n:ℝ)+2)) * ‖v‖ := by
  rw [ambient_succ, norm_smul, norm_inv]
  have hc : ‖(n:ℂ)+2‖ = (n:ℝ)+2 := by
    norm_cast
  rw [hc]
  have hd : ‖(if j=i then v else 0)‖ ≤ ‖v‖ := by split <;> simp [norm_nonneg]
  have hb := (private_shift_contract j n (back i n v)).trans (private_back_contract i n v)
  calc
    _ ≤ ((n:ℝ)+2)⁻¹ * (‖(if j=i then v else 0)‖ + ‖shift j n (back i n v)‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ ≤ ((n:ℝ)+2)⁻¹ * (‖v‖ + ‖v‖) :=
      mul_le_mul_of_nonneg_left (add_le_add hd hb) (by positivity)
    _ = _ := by ring
#print axioms private_ambient_bound
end AD470.DAGrade

namespace AD470.PrivateCompression
open ContinuousLinearMap
open scoped InnerProductSpace
variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [InnerProductSpace ℂ G]
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]
variable (K : Submodule ℂ E) (L : Submodule ℂ F) (M : Submodule ℂ G)

theorem norm_commutator [CompleteSpace M] (A B : F →L[ℂ] G) (a b : E →L[ℂ] F)
    (ha : ∀ x ∈ K, a x ∈ L) (hA : ∀ x ∈ L, A x ∈ M)
    {c r : ℝ} (hr : 0 ≤ r)
    (ambient : ∀ x : F, ‖adjoint A (B x) - b (adjoint a x)‖ ≤ c * ‖x‖)
    (crossA : ∀ y : M, ‖Lᗮ.orthogonalProjection (adjoint A y.val)‖^2 ≤ r * ‖y‖^2)
    (crossB : ∀ y : M, ‖Lᗮ.orthogonalProjection (adjoint B y.val)‖^2 ≤ r * ‖y‖^2)
    (y : Lᗮ) :
    ‖adjoint (comp L M A) (comp L M B y) - comp K L b (adjoint (comp K L a) y)‖ ≤
      (c+r) * ‖y‖ := by
  have bound (T : F →L[ℂ] G)
      (h : ∀ z : M, ‖Lᗮ.orthogonalProjection (adjoint T z.val)‖^2 ≤ r * ‖z‖^2) :
      ‖adjoint (cross L M T)‖ ≤ Real.sqrt r := by
    apply opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro z
    rw [cross_adjoint]
    have hs : (Real.sqrt r * ‖z‖)^2 = r * ‖z‖^2 := by rw [mul_pow, Real.sq_sqrt hr]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp (hs ▸ h z)
  have hb : ‖cross L M B‖ ≤ Real.sqrt r := by
    rw [← LinearIsometryEquiv.norm_map (adjoint (𝕜 := ℂ)) (cross L M B)]
    exact bound B crossB
  have hop : ‖adjoint (cross L M A) (cross L M B y)‖ ≤ r * ‖y‖ := by
    have h1 := (adjoint (cross L M A)).le_opNorm (cross L M B y)
    have h2 := (cross L M B).le_opNorm y
    calc
      _ ≤ Real.sqrt r * (Real.sqrt r * ‖y‖) := h1.trans (mul_le_mul (bound A crossA)
        (h2.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (norm_nonneg _) (Real.sqrt_nonneg _))
      _ = _ := by rw [← mul_assoc, ← sq, Real.sq_sqrt hr]
  rw [commutator K L M A B a b ha hA]
  refine (norm_sub_le _ _).trans ?_
  have hproj (x : F) : ‖Lᗮ.orthogonalProjection x‖ ≤ ‖x‖ :=
    (Lᗮ.orthogonalProjection.le_opNorm x).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right Lᗮ.orthogonalProjection_norm_le (norm_nonneg x))
  exact (add_le_add ((hproj _).trans (ambient y.val)) hop).trans_eq (by rw [add_mul]; rfl)
#print axioms norm_commutator
end AD470.PrivateCompression

namespace AD470.DAGrade
open ContinuousLinearMap
variable {d : ℕ}
noncomputable def private_uniform_K (hd : 0 < d) (I : Ideal (Poly d)) (hproper : I ≠ ⊤) (hI : Graded I) : ℝ :=
  Classical.choose (uniform_defect hd I hproper hI)

noncomputable def private_uniform_compression (hd : 0 < d) (I : Ideal (Poly d)) (hproper : I ≠ ⊤)
    (hI : Graded I) (i j : Fin d) (n : ℕ) (y : quotientBlock I (n+1)) :=
  let K := private_uniform_K hd I hproper hI
  have spec := Classical.choose_spec (uniform_defect hd I hproper hI)
  have hr : 0 ≤ K / ((n : ℝ)+1+1) := div_nonneg spec.1 (by positivity)
  AD470.PrivateCompression.norm_commutator (idealBlock I n) (idealBlock I (n+1)) (idealBlock I (n+2))
    (shift i (n+1)) (shift j (n+1)) (shift i n) (shift j n)
    (private_shift_invariant I i n) (private_shift_invariant I i (n+1)) hr
    (fun x => by simpa only [shift_adjoint] using private_ambient_bound i j n x)
    (fun z => by simpa only [shift_adjoint, Nat.cast_add, Nat.cast_one] using spec.2 (n+1) i z)
    (fun z => by simpa only [shift_adjoint, Nat.cast_add, Nat.cast_one] using spec.2 (n+1) j z) y

#check private_uniform_compression
#print axioms private_uniform_compression
end AD470.DAGrade

noncomputable section
set_option linter.unusedSectionVars false
open scoped ENNReal
open ContinuousLinearMap
namespace AD470.PrivateShift
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]
  [∀ n, InnerProductSpace ℂ (E n)]

def up (T : ∀ n, E n →L[ℂ] E (n+1)) (x : lp E 2) : ∀ n, E n
  | 0 => 0
  | n+1 => T n (x n)

private theorem up_sq (T : ∀ n, E n →L[ℂ] E (n+1)) (ht : ∀ n, ‖T n‖ ≤ 1)
    (x : lp E 2) (n : ℕ) : ‖up T x (n+1)‖^2 ≤ ‖x n‖^2 := by
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  exact ((T n).le_opNorm (x n)).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (ht n) (norm_nonneg (x n)))

private theorem sqmem (x : lp E 2) : Summable (fun n => ‖x n‖ ^ 2) := by
  simpa [Real.rpow_two] using (lp.memℓp x).summable (by norm_num : 0 < (2:ℝ≥0∞).toReal)

private theorem norm_sq (x : lp E 2) : ‖x‖ ^ 2 = ∑' n, ‖x n‖ ^ 2 := by
  simpa [Real.rpow_two] using lp.norm_rpow_eq_tsum (p := (2:ℝ≥0∞)) (by norm_num) x

private theorem up_sum (T : ∀ n, E n →L[ℂ] E (n+1)) (ht : ∀ n, ‖T n‖ ≤ 1)
    (x : lp E 2) : Summable (fun n => ‖up T x n‖^2) :=
  (summable_nat_add_iff 1).mp
    (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (up_sq T ht x) (sqmem x))

def upLp (T : ∀ n, E n →L[ℂ] E (n+1)) (ht : ∀ n, ‖T n‖ ≤ 1) (x : lp E 2) : lp E 2 :=
  ⟨up T x, memℓp_gen (by simpa [Real.rpow_two] using up_sum T ht x)⟩

theorem upLp_contract (T : ∀ n, E n →L[ℂ] E (n+1)) (ht : ∀ n, ‖T n‖ ≤ 1)
    (x : lp E 2) : ‖upLp T ht x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq, norm_sq x]
  change (∑' n, ‖up T x n‖^2) ≤ _
  rw [(up_sum T ht x).tsum_eq_zero_add]
  simp only [up, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add]
  exact ((summable_nat_add_iff 1).mpr (up_sum T ht x)).tsum_le_tsum
    (up_sq T ht x) (sqmem x)

def forward (T : ∀ n, E n →L[ℂ] E (n+1)) (ht : ∀ n, ‖T n‖ ≤ 1) : lp E 2 →L[ℂ] lp E 2 :=
  ({ toFun := upLp T ht
     map_add' := by intro x y; ext n; cases n <;> simp [upLp, up]
     map_smul' := by intro c x; ext n; cases n <;> simp [upLp, up] } : lp E 2 →ₗ[ℂ] lp E 2).mkContinuous 1
    (by simpa only [one_mul] using upLp_contract T ht)

#print axioms forward

variable [∀ n, CompleteSpace (E n)]

def down (T : ∀ n, E n →L[ℂ] E (n+1)) (x : lp E 2) (n : ℕ) : E n :=
  adjoint (T n) (x (n+1))

private theorem down_sq (T : ∀ n, E n →L[ℂ] E (n+1)) (ht : ∀ n, ‖T n‖ ≤ 1)
    (x : lp E 2) (n : ℕ) : ‖down T x n‖^2 ≤ ‖x (n+1)‖^2 := by
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  apply ((adjoint (T n)).le_opNorm (x (n+1))).trans
  rw [LinearIsometryEquiv.norm_map]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (ht n) (norm_nonneg (x (n+1)))

private theorem down_sum (T : ∀ n, E n →L[ℂ] E (n+1)) (ht : ∀ n, ‖T n‖ ≤ 1)
    (x : lp E 2) : Summable (fun n => ‖down T x n‖^2) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (down_sq T ht x) ((summable_nat_add_iff 1).mpr (sqmem x))

def downLp (T : ∀ n, E n →L[ℂ] E (n+1)) (ht : ∀ n, ‖T n‖ ≤ 1) (x : lp E 2) : lp E 2 :=
  ⟨down T x, memℓp_gen (by simpa [Real.rpow_two] using down_sum T ht x)⟩

theorem downLp_contract (T : ∀ n, E n →L[ℂ] E (n+1)) (ht : ∀ n, ‖T n‖ ≤ 1)
    (x : lp E 2) : ‖downLp T ht x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq, norm_sq x]
  change (∑' n, ‖down T x n‖^2) ≤ _
  rw [(sqmem x).tsum_eq_zero_add]
  exact ((down_sum T ht x).tsum_le_tsum (down_sq T ht x) ((summable_nat_add_iff 1).mpr (sqmem x))).trans
    (le_add_of_nonneg_left (sq_nonneg _))

def backward (T : ∀ n, E n →L[ℂ] E (n+1)) (ht : ∀ n, ‖T n‖ ≤ 1) : lp E 2 →L[ℂ] lp E 2 :=
  ({ toFun := downLp T ht
     map_add' := by intro x y; ext n; simp [downLp, down]
     map_smul' := by intro c x; ext n; simp [downLp, down] } : lp E 2 →ₗ[ℂ] lp E 2).mkContinuous 1
    (by simpa only [one_mul] using downLp_contract T ht)

theorem backward_eq_adjoint (T : ∀ n, E n →L[ℂ] E (n+1)) (ht : ∀ n, ‖T n‖ ≤ 1) :
    backward T ht = adjoint (forward T ht) := by
  rw [eq_adjoint_iff]
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum,
    (lp.summable_inner x (forward T ht y)).tsum_eq_zero_add]
  have hz : (forward T ht y) 0 = 0 := rfl
  rw [hz, inner_zero_right, zero_add]
  apply tsum_congr
  intro n
  change @inner ℂ _ _ (adjoint (T n) (x (n+1))) (y n) =
    @inner ℂ _ _ (x (n+1)) (T n (y n))
  exact adjoint_inner_left (T n) (y n) (x (n+1))

#print axioms backward_eq_adjoint

def commutatorBlocks (A B : ∀ n, E n →L[ℂ] E (n+1)) : ∀ n, E n →L[ℂ] E n
  | 0 => adjoint (A 0) ∘L B 0
  | n+1 => (adjoint (A (n+1)) ∘L B (n+1)) - (B n ∘L adjoint (A n))

theorem commutator_apply (A B : ∀ n, E n →L[ℂ] E (n+1))
    (hA : ∀ n, ‖A n‖ ≤ 1) (hB : ∀ n, ‖B n‖ ≤ 1) (x : lp E 2) (n : ℕ) :
    ((adjoint (forward A hA) ∘L forward B hB - forward B hB ∘L adjoint (forward A hA)) x) n =
      commutatorBlocks A B n (x n) := by
  rw [← backward_eq_adjoint]
  cases n with
  | zero =>
      change adjoint (A 0) (B 0 (x 0)) - 0 = adjoint (A 0) (B 0 (x 0))
      exact sub_zero _
  | succ n => rfl

#print axioms commutator_apply
end AD470.PrivateShift

namespace AD470.DAGrade
open ContinuousLinearMap
variable {d : ℕ}

def private_quotient_block_shift (I : Ideal (Poly d)) (i : Fin d) (n : ℕ) :=
  AD470.PrivateCompression.comp (idealBlock I n) (idealBlock I (n+1)) (shift i n)

theorem private_quotient_block_shift_norm (I : Ideal (Poly d)) (i : Fin d) (n : ℕ) :
    ‖private_quotient_block_shift I i n‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  change ‖(quotientBlock I (n+1)).orthogonalProjection (shift i n x.val)‖ ≤ 1 * ‖x‖
  let P := (quotientBlock I (n+1)).orthogonalProjection
  have hp : ‖P‖ ≤ 1 := Submodule.orthogonalProjection_norm_le _
  rw [one_mul]
  have h := (P.le_opNorm (shift i n x.val)).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hp (norm_nonneg (shift i n x.val)))
  exact h.trans (private_shift_contract i n x.val)

abbrev QFamily (I : Ideal (Poly d)) (n : ℕ) : Type := ↥(quotientBlock I n)

def private_quotient_shift (I : Ideal (Poly d)) (i : Fin d) :=
  @AD470.PrivateShift.forward (QFamily I)
    (fun n => inferInstanceAs (NormedAddCommGroup (QFamily I n)))
    (fun n => inferInstanceAs (InnerProductSpace ℂ (QFamily I n)))
    (private_quotient_block_shift I i) (private_quotient_block_shift_norm I i)

def private_global_commutator_apply (I : Ideal (Poly d)) (i j : Fin d) :=
  @AD470.PrivateShift.commutator_apply (QFamily I)
    (fun n => inferInstanceAs (NormedAddCommGroup (QFamily I n)))
    (fun n => inferInstanceAs (InnerProductSpace ℂ (QFamily I n)))
    (fun n => Submodule.instOrthogonalCompleteSpace (idealBlock I n))
    (private_quotient_block_shift I i) (private_quotient_block_shift I j)
    (private_quotient_block_shift_norm I i) (private_quotient_block_shift_norm I j)

#check private_global_commutator_apply
#print axioms private_global_commutator_apply
end AD470.DAGrade

noncomputable section
open scoped ENNReal
namespace AD470.PrivateL2

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]

theorem norm_sq (x : lp E 2) : ‖x‖ ^ 2 = ∑' n, ‖x n‖ ^ 2 := by
  simpa [Real.rpow_two] using lp.norm_rpow_eq_tsum (p := (2:ℝ≥0∞)) (by norm_num) x

theorem summable_sq (x : lp E 2) : Summable (fun n => ‖x n‖ ^ 2) := by
  simpa [Real.rpow_two] using (lp.memℓp x).summable (by norm_num : 0 < (2:ℝ≥0∞).toReal)

variable [∀ n, NormedSpace ℂ (E n)]

theorem pointwise_sq (T : ∀ n, E n →L[ℂ] E n) {B : ℝ} (_hB : 0 ≤ B)
    (h : ∀ n, ‖T n‖ ≤ B) (x : lp E 2) (n : ℕ) : ‖T n (x n)‖ ^ 2 ≤ B^2 * ‖x n‖ ^ 2 := by
  have hn := ((T n).le_opNorm (x n)).trans (mul_le_mul_of_nonneg_right (h n) (norm_nonneg _))
  simpa only [mul_pow] using (pow_le_pow_left₀ (norm_nonneg _) hn 2)

theorem sum_image (T : ∀ n, E n →L[ℂ] E n) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ n, ‖T n‖ ≤ B) (x : lp E 2) : Summable (fun n => ‖T n (x n)‖ ^ 2) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (pointwise_sq T hB h x) ((summable_sq x).mul_left _)

def image (T : ∀ n, E n →L[ℂ] E n) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ n, ‖T n‖ ≤ B) (x : lp E 2) : lp E 2 :=
  ⟨fun n => T n (x n), memℓp_gen (by simpa [Real.rpow_two] using sum_image T hB h x)⟩

theorem image_norm (T : ∀ n, E n →L[ℂ] E n) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ n, ‖T n‖ ≤ B) (x : lp E 2) : ‖image T hB h x‖ ≤ B * ‖x‖ := by
  have hs : ‖image T hB h x‖ ^ 2 ≤ (B * ‖x‖)^2 := by
    rw [norm_sq, mul_pow, norm_sq x, ← tsum_mul_left]
    exact (sum_image T hB h x).tsum_le_tsum (pointwise_sq T hB h x) ((summable_sq x).mul_left _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))).mp hs

def diagonal (T : ∀ n, E n →L[ℂ] E n) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ n, ‖T n‖ ≤ B) : lp E 2 →L[ℂ] lp E 2 :=
  ({ toFun := image T hB h
     map_add' := by intro x y; ext n; exact map_add (T n) (x n) (y n)
     map_smul' := by intro c x; ext n; exact map_smul (T n) c (x n) } : lp E 2 →ₗ[ℂ] lp E 2).mkContinuous B
    (image_norm T hB h)

theorem tail_norm (T : ∀ n, E n →L[ℂ] E n) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ n, ‖T n‖ ≤ B / ((n:ℝ)+1)) (N : ℕ) :
    ∃ S : lp E 2 →L[ℂ] lp E 2, ‖S‖ ≤ B / ((N:ℝ)+1) ∧
      ∀ x n, S x n = if N ≤ n then T n (x n) else 0 := by
  let U (n : ℕ) := if N ≤ n then T n else 0
  have hp : 0 ≤ B / ((N:ℝ)+1) := div_nonneg hB (by positivity)
  have hb (n : ℕ) : ‖U n‖ ≤ B / ((N:ℝ)+1) := by
    by_cases hn : N ≤ n
    · simp only [U, if_pos hn]
      exact (h n).trans (div_le_div_of_nonneg_left hB (by positivity)
        (add_le_add_right (by exact_mod_cast hn) 1))
    · simpa [U, hn] using hp
  refine ⟨diagonal U hp hb, ContinuousLinearMap.opNorm_le_bound _ hp (image_norm U hp hb), ?_⟩
  intro x n
  change U n (x n) = _
  by_cases hn : N ≤ n <;> simp [U, hn]

theorem finite_truncation [∀ n, FiniteDimensional ℂ (E n)]
    (T : ∀ n, E n →L[ℂ] E n) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ n, ‖T n‖ ≤ B / ((n:ℝ)+1)) :
    ∃ (D : lp E 2 →L[ℂ] lp E 2), (∀ x n, D x n = T n (x n)) ∧
      ∀ N : ℕ, ∃ A : lp E 2 →L[ℂ] lp E 2,
        FiniteDimensional ℂ (LinearMap.range A.toLinearMap) ∧
        Module.finrank ℂ (LinearMap.range A.toLinearMap) ≤ ∑ n : Fin N, Module.finrank ℂ (E n.val) ∧ ‖D-A‖ ≤ B / ((N:ℝ)+1) := by
  have hb (n : ℕ) : ‖T n‖ ≤ B := by
    apply (h n).trans
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [hB, (show (0 : ℝ) ≤ n by positivity)]
  let D := diagonal T hB hb
  have act (x : lp E 2) (n : ℕ) : D x n = T n (x n) := rfl
  refine ⟨D,act,?_⟩
  intro N
  obtain ⟨S, hS, eS⟩ := tail_norm T hB h N
  let A := D-S
  have supp (x : lp E 2) (n : ℕ) (hn : N ≤ n) : A x n = 0 := by
    change D x n - S x n = 0
    rw [act,eS,if_pos hn,sub_self]
  let proj : (LinearMap.range A.toLinearMap) →ₗ[ℂ] (∀ n : Fin N, E n.val) :=
    { toFun := fun z n => z.val n.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective proj := by
    intro x y hxy
    apply Subtype.ext
    ext n
    by_cases hn : n < N
    · exact congrFun hxy ⟨n,hn⟩
    · obtain ⟨a,ha⟩ := x.property
      obtain ⟨b,hb⟩ := y.property
      change A a = x.val at ha
      change A b = y.val at hb
      rw [← ha,← hb,supp _ _ (Nat.le_of_not_gt hn),supp _ _ (Nat.le_of_not_gt hn)]
  letI := FiniteDimensional.of_injective proj inj
  refine ⟨A,inferInstance,?_,?_⟩
  · rw [← Module.finrank_pi_fintype]
    exact LinearMap.finrank_le_finrank_of_injective inj
  · have he : D-A = S := by dsimp [A]; abel
    rwa [he]
#print axioms tail_norm
#print axioms finite_truncation
end AD470.PrivateL2

namespace AD470.PrivateShift
open ContinuousLinearMap
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)]
  [∀ n, CompleteSpace (E n)]
theorem blocks_bound (A B : ∀ n, E n →L[ℂ] E (n+1))
    (hA : ∀ n, ‖A n‖ ≤ 1) (hB : ∀ n, ‖B n‖ ≤ 1) {C : ℝ} (hC : 1 ≤ C)
    (hs : ∀ n (x : E (n+1)), ‖commutatorBlocks A B (n+1) x‖ ≤ C / ((n:ℝ)+2) * ‖x‖) :
    ∀ n, ‖commutatorBlocks A B n‖ ≤ C / ((n:ℝ)+1) := by
  intro n
  cases n with
  | zero =>
    change ‖adjoint (A 0) ∘L B 0‖ ≤ _
    have h := opNorm_comp_le (adjoint (A 0)) (B 0)
    rw [LinearIsometryEquiv.norm_map] at h
    have hm := mul_le_mul (hA 0) (hB 0) (norm_nonneg (B 0)) zero_le_one
    have hm' : ‖A 0‖ * ‖B 0‖ ≤ 1 := by simpa only [one_mul] using hm
    exact h.trans (hm'.trans (by simpa using hC))
  | succ n =>
    apply opNorm_le_bound _ (div_nonneg (le_trans zero_le_one hC) (by positivity))
    intro x
    convert hs n x using 2
    push_cast
    ring

theorem blocks_bound_split (A B : ∀ n, E n →L[ℂ] E (n+1))
    (hA : ∀ n, ‖A n‖ ≤ 1) (hB : ∀ n, ‖B n‖ ≤ 1) {K : ℝ} (hK : 0 ≤ K)
    (hs : ∀ n (x : E (n+1)),
      ‖adjoint (A (n+1)) (B (n+1) x) - B n (adjoint (A n) x)‖ ≤
        (2 / ((n:ℝ)+2) + K / ((n:ℝ)+1+1)) * ‖x‖) :
    ∀ n, ‖commutatorBlocks A B n‖ ≤ (2+K) / ((n:ℝ)+1) := by
  apply blocks_bound A B hA hB (le_trans (by norm_num : (1:ℝ) ≤ 2) (le_add_of_nonneg_right hK))
  intro n x
  have q := hs n x
  have he : 2 / ((n:ℝ)+2) + K / ((n:ℝ)+1+1) = (2+K)/((n:ℝ)+2) := by ring
  rw [he] at q
  exact q
end AD470.PrivateShift
namespace AD470.DAGrade
open ContinuousLinearMap
open scoped ENNReal BigOperators
variable {d : ℕ}

def qBlockComm (I : Ideal (Poly d)) (i j : Fin d) :=
  @AD470.PrivateShift.commutatorBlocks (QFamily I)
    (fun n => inferInstanceAs (NormedAddCommGroup (QFamily I n)))
    (fun n => inferInstanceAs (InnerProductSpace ℂ (QFamily I n)))
    (fun n => Submodule.instOrthogonalCompleteSpace (idealBlock I n))
    (private_quotient_block_shift I i) (private_quotient_block_shift I j)


def qBlockComm_bound (hd : 0<d) (I : Ideal (Poly d)) (hproper : I ≠ ⊤)
    (hI : Graded I) (i j : Fin d) :=
  let K := private_uniform_K hd I hproper hI
  have hK : 0 ≤ K := (Classical.choose_spec (uniform_defect hd I hproper hI)).1
  @AD470.PrivateShift.blocks_bound_split (QFamily I)
    (fun n => inferInstanceAs (NormedAddCommGroup (QFamily I n)))
    (fun n => inferInstanceAs (InnerProductSpace ℂ (QFamily I n)))
    (fun n => Submodule.instOrthogonalCompleteSpace (idealBlock I n))
    (private_quotient_block_shift I i) (private_quotient_block_shift I j)
    (private_quotient_block_shift_norm I i) (private_quotient_block_shift_norm I j)
    K hK (private_uniform_compression hd I hproper hI i j)

def qTrunc (hd : 0<d) (I : Ideal (Poly d)) (hproper : I ≠ ⊤)
    (hI : Graded I) (i j : Fin d) :=
  @AD470.PrivateL2.finite_truncation (QFamily I)
    (fun n => inferInstanceAs (NormedAddCommGroup (QFamily I n)))
    (fun n => inferInstanceAs (NormedSpace ℂ (QFamily I n)))
    (fun n => inferInstanceAs (FiniteDimensional ℂ (QFamily I n)))
    (qBlockComm I i j)
    (2+private_uniform_K hd I hproper hI)
    (add_nonneg (by norm_num) (Classical.choose_spec (uniform_defect hd I hproper hI)).1)
    (qBlockComm_bound hd I hproper hI i j)
#check qTrunc
#print axioms qTrunc
end AD470.DAGrade

namespace AD470.PrivateShift
open ContinuousLinearMap Filter
open scoped ENNReal Topology
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)]
  [∀ n, CompleteSpace (E n)] [∀ n, FiniteDimensional ℂ (E n)]

def globalComm (A B : ∀ n, E n →L[ℂ] E (n+1)) (hA : ∀ n, ‖A n‖ ≤ 1)
    (hB : ∀ n, ‖B n‖ ≤ 1) :=
  adjoint (forward A hA) ∘L forward B hB - forward B hB ∘L adjoint (forward A hA)

theorem global_approx (A B : ∀ n, E n →L[ℂ] E (n+1)) (hA : ∀ n, ‖A n‖ ≤ 1)
    (hB : ∀ n, ‖B n‖ ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n, ‖commutatorBlocks A B n‖ ≤ C / ((n:ℝ)+1)) :
    ∀ N : ℕ, ∃ F : lp E 2 →L[ℂ] lp E 2,
        FiniteDimensional ℂ (LinearMap.range F.toLinearMap) ∧
        Module.finrank ℂ (LinearMap.range F.toLinearMap) ≤
          ∑ n : Fin N, Module.finrank ℂ (E n.val) ∧
        ‖globalComm A B hA hB - F‖ ≤ C / ((N:ℝ)+1) := by
  obtain ⟨D, hD, ha⟩ := AD470.PrivateL2.finite_truncation (commutatorBlocks A B) hC h
  have he : globalComm A B hA hB = D := by
    apply ContinuousLinearMap.ext
    intro x
    ext n
    exact (commutator_apply A B hA hB x n).trans (hD x n).symm
  rw [he]
  exact ha

theorem compact_of_approx {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (C : ℝ)
    (h : ∀ N : ℕ, ∃ F : H →L[ℂ] H,
      FiniteDimensional ℂ (LinearMap.range F.toLinearMap) ∧
        ‖T-F‖ ≤ C / ((N:ℝ)+1)) : IsCompactOperator T := by
  choose F hF hbound using h
  have hlim : Tendsto (fun n : ℕ => C / ((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      ((tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat C))
  have ht : Tendsto F atTop (𝓝 T) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
    rw [norm_sub_rev]
    exact hbound n
  apply isCompactOperator_of_tendsto ht
  apply Filter.Eventually.of_forall
  intro n
  letI := hF n
  let G := (F n).codRestrict (LinearMap.range (F n).toLinearMap) (fun x => ⟨x,rfl⟩)
  change IsCompactOperator (F n : H →ₛₗ[RingHom.id ℂ] H)
  rw [isCompactOperator_iff_image_closedBall_subset_compact _ zero_lt_one]
  refine ⟨Subtype.val '' Metric.closedBall (0 : LinearMap.range (F n).toLinearMap) ‖F n‖,
    (isCompact_closedBall _ _).image continuous_subtype_val, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨G x, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  change ‖F n x‖ ≤ ‖F n‖
  have hx' : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hb := mul_le_mul_of_nonneg_left hx' (norm_nonneg (F n))
  rw [mul_one] at hb
  exact ((F n).le_opNorm x).trans hb

theorem global_compact (A B : ∀ n, E n →L[ℂ] E (n+1)) (hA : ∀ n, ‖A n‖ ≤ 1)
    (hB : ∀ n, ‖B n‖ ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n, ‖commutatorBlocks A B n‖ ≤ C / ((n:ℝ)+1)) :
    IsCompactOperator (globalComm A B hA hB) := by
  apply compact_of_approx _ C
  intro N
  obtain ⟨F, hF, _, hnorm⟩ := global_approx A B hA hB hC h N
  exact ⟨F,hF,hnorm⟩
#print axioms global_approx
#print axioms global_compact
end AD470.PrivateShift
namespace AD470.DAGrade
open ContinuousLinearMap
variable {d : ℕ}
def qGlobalCompact (hd : 0<d) (I : Ideal (Poly d)) (hproper : I ≠ ⊤)
    (hI : Graded I) (i j : Fin d) :=
  @AD470.PrivateShift.global_compact (QFamily I)
    (fun n => inferInstanceAs (NormedAddCommGroup (QFamily I n)))
    (fun n => inferInstanceAs (InnerProductSpace ℂ (QFamily I n)))
    (fun n => Submodule.instOrthogonalCompleteSpace (idealBlock I n))
    (fun n => inferInstanceAs (FiniteDimensional ℂ (QFamily I n)))
    (private_quotient_block_shift I i) (private_quotient_block_shift I j)
    (private_quotient_block_shift_norm I i) (private_quotient_block_shift_norm I j)
    (2+private_uniform_K hd I hproper hI)
    (add_nonneg (by norm_num) (Classical.choose_spec (uniform_defect hd I hproper hI)).1)
    (qBlockComm_bound hd I hproper hI i j)
#check qGlobalCompact
#print axioms qGlobalCompact
end AD470.DAGrade


noncomputable section
open MvPolynomial
open scoped BigOperators
namespace AD470.PrivateDimension

variable {k R ι σ α : Type*} [Field k] [CommRing R] [Algebra k R] [Fintype α]

def evalVec (g : MvPolynomial σ k →ₐ[k] R) (e : α → R) (v : α → MvPolynomial σ k) : R :=
  ∑ a, g (v a) * e a

def coeffStep (M : ι → α → α → MvPolynomial σ k) (i : ι)
    (v : α → MvPolynomial σ k) : α → MvPolynomial σ k :=
  fun a => ∑ b, M i a b * v b

theorem coeffStep_degree (M : ι → α → α → MvPolynomial σ k) {D : ℕ}
    (hM : ∀ i a b, (M i a b).totalDegree ≤ D) (i : ι)
    (v : α → MvPolynomial σ k) {m : ℕ} (hv : ∀ b, (v b).totalDegree ≤ m) (a : α) :
    (coeffStep M i v a).totalDegree ≤ D+m :=
  totalDegree_finsetSum_le fun b _ =>
    (totalDegree_mul _ _).trans (Nat.add_le_add (hM i a b) (hv b))

theorem evalStep (g : MvPolynomial σ k →ₐ[k] R) (e : α → R) (z : ι → R)
    (M : ι → α → α → MvPolynomial σ k)
    (hm : ∀ i b, evalVec g e (fun a => M i a b) = z i * e b)
    (i : ι) (v : α → MvPolynomial σ k) :
    evalVec g e (coeffStep M i v) = z i * evalVec g e v := by
  simp only [evalVec, coeffStep, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← mul_assoc, mul_comm (z i) (g (v b)), mul_assoc, ← hm, evalVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ac_rfl

def wordCoeffs (M : ι → α → α → MvPolynomial σ k) (c : α → MvPolynomial σ k) :
    List ι → α → MvPolynomial σ k
  | [] => c
  | i :: w => coeffStep M i (wordCoeffs M c w)

theorem wordCoeffs_degree (M : ι → α → α → MvPolynomial σ k)
    (c : α → MvPolynomial σ k) {D : ℕ}
    (hc : ∀ a, (c a).totalDegree ≤ D)
    (hM : ∀ i a b, (M i a b).totalDegree ≤ D) (w : List ι) (a : α) :
    (wordCoeffs M c w a).totalDegree ≤ D*(w.length+1) := by
  induction w generalizing a with
  | nil => simpa [wordCoeffs] using hc a
  | cons i w ih =>
    change (coeffStep M i (wordCoeffs M c w) a).totalDegree ≤ D*(w.length+1+1)
    rw [Nat.mul_succ, Nat.add_comm (D*(w.length+1)) D]
    exact coeffStep_degree M hM i _ ih a

theorem evalWord (g : MvPolynomial σ k →ₐ[k] R) (e : α → R) (z : ι → R)
    (M : ι → α → α → MvPolynomial σ k) (c : α → MvPolynomial σ k)
    (hc : evalVec g e c = 1)
    (hm : ∀ i b, evalVec g e (fun a => M i a b) = z i * e b) (w : List ι) :
    evalVec g e (wordCoeffs M c w) = (w.map z).prod := by
  induction w with
  | nil => exact hc
  | cons i w ih => rw [wordCoeffs, evalStep _ _ _ _ hm, ih, List.map_cons, List.prod_cons]

#print axioms wordCoeffs_degree
#print axioms evalWord
end AD470.PrivateDimension

namespace AD470.PrivateDimension
open MvPolynomial
open scoped BigOperators
variable {k R ι σ : Type*} [Field k] [CommRing R] [Algebra k R] [Fintype ι]

theorem normalization_matrices (g : MvPolynomial σ k →ₐ[k] R)
    (hf : g.Finite) (z : ι → R) :
    ∃ (S : Finset R) (c : S → MvPolynomial σ k) (M : ι → S → S → MvPolynomial σ k) (D : ℕ),
      evalVec g (fun a : S => a.val) c = 1 ∧
      (∀ i b, evalVec g (fun a : S => a.val) (fun a => M i a b) = z i * b.val) ∧
      (∀ a, (c a).totalDegree ≤ D) ∧
      ∀ i a b, (M i a b).totalDegree ≤ D := by
  classical
  letI : Algebra (MvPolynomial σ k) R := g.toRingHom.toAlgebra
  have hfin : Module.Finite (MvPolynomial σ k) R := hf
  obtain ⟨S, hS⟩ := hfin
  let e : S → R := Subtype.val
  have hgen : ⊤ ≤ Submodule.span (MvPolynomial σ k) (Set.range e) := by
    rw [show Set.range e = (S : Set R) from Subtype.range_val]
    exact hS.ge
  have hrepr (x : R) : ∃ v, evalVec g e v = x := by
    obtain ⟨v, hv⟩ := (Submodule.top_le_span_range_iff_forall_exists_fun (MvPolynomial σ k)).mp hgen x
    exact ⟨v, hv⟩
  obtain ⟨c,hc⟩ := hrepr 1
  have hm (i : ι) (b : S) := hrepr (z i * b.val)
  choose M hM using hm
  let dc := Finset.univ.sup (fun a : S => (c a).totalDegree)
  let dm := Finset.univ.sup (fun x : ι × S × S => (M x.1 x.2.2 x.2.1).totalDegree)
  refine ⟨S,c,(fun i a b => M i b a),dc+dm,hc,hM,?_,?_⟩
  · intro a
    exact (Finset.le_sup (f := fun a : S => (c a).totalDegree) (Finset.mem_univ a)).trans
      (Nat.le_add_right _ _)
  · intro i a b
    exact (Finset.le_sup (f := fun x : ι × S × S => (M x.1 x.2.2 x.2.1).totalDegree)
      (Finset.mem_univ (i,a,b))).trans (Nat.le_add_left _ _)

#print axioms normalization_matrices
end AD470.PrivateDimension

namespace AD470.PrivateDimension
open MvPolynomial
variable {k ι : Type*} [Field k]

theorem monomial_as_word (m : ι →₀ ℕ) :
    ∃ w : List ι, w.length = m.degree ∧ (w.map (X : ι → MvPolynomial ι k)).prod = monomial m 1 := by
  classical
  induction m using Finsupp.induction_linear with
  | zero => exact ⟨[],by simp,by simp⟩
  | add a b ha hb =>
    obtain ⟨u,hu,eu⟩ := ha
    obtain ⟨v,hv,ev⟩ := hb
    refine ⟨u++v, by rw [List.length_append,hu,hv,Finsupp.degree_add],?_⟩
    rw [List.map_append,List.prod_append,eu,ev,monomial_mul,one_mul]
  | single i n =>
    refine ⟨List.replicate n i,by simp,?_⟩
    rw [List.map_replicate,List.prod_replicate]
    simp [monomial_eq]

#print axioms monomial_as_word
end AD470.PrivateDimension

namespace AD470.PrivateDimension
open MvPolynomial
open scoped BigOperators
variable {k R ι σ α : Type*} [Field k] [CommRing R] [Algebra k R] [Fintype α]

def evalVecLinear (g : MvPolynomial σ k →ₐ[k] R) (e : α → R) :
    (α → MvPolynomial σ k) →ₗ[k] R :=
  ∑ a, (LinearMap.mul k R).flip (e a) ∘ₗ g.toLinearMap ∘ₗ LinearMap.proj a

@[simp] theorem evalVecLinear_apply (g : MvPolynomial σ k →ₐ[k] R) (e : α → R)
    (v : α → MvPolynomial σ k) : evalVecLinear g e v = evalVec g e v := by
  simp [evalVecLinear, evalVec, LinearMap.sum_apply]

theorem bounded_poly_coefficients (g : MvPolynomial σ k →ₐ[k] R) (e : α → R)
    (φ : MvPolynomial ι k →ₐ[k] R) (M : ι → α → α → MvPolynomial σ k)
    (c : α → MvPolynomial σ k) {D N : ℕ}
    (hc : evalVec g e c = 1)
    (hm : ∀ i b, evalVec g e (fun a => M i a b) = φ (X i) * e b)
    (hcD : ∀ a, (c a).totalDegree ≤ D)
    (hmD : ∀ i a b, (M i a b).totalDegree ≤ D)
    (f : MvPolynomial ι k) (hf : f.totalDegree ≤ N) :
    ∃ v : α → MvPolynomial σ k, evalVec g e v = φ f ∧
      ∀ a, (v a).totalDegree ≤ D*(N+1) := by
  classical
  choose w hLen hWord using (fun m : ι →₀ ℕ => monomial_as_word (k := k) m)
  let v (m : ι →₀ ℕ) : α → MvPolynomial σ k :=
    (coeff m f) • wordCoeffs M c (w m)
  have hrepr (m : ι →₀ ℕ) : evalVecLinear g e (v m) = φ (monomial m (coeff m f)) := by
    rw [show v m = _ from rfl, map_smul, evalVecLinear_apply, evalWord g e _ M c hc hm]
    have hprod : ((w m).map (fun i => φ (X i))).prod = φ (monomial m 1) := by
      rw [← hWord m, map_list_prod, List.map_map]
      rfl
    rw [hprod, ← map_smul]
    congr 1
    simp only [smul_monomial, smul_eq_mul, mul_one]
  refine ⟨∑ m ∈ f.support, v m, ?_, ?_⟩
  · rw [← evalVecLinear_apply, map_sum]
    simp_rw [hrepr]
    rw [← map_sum]
    exact congrArg φ (as_sum f).symm
  · intro a
    rw [Finset.sum_apply]
    refine totalDegree_finsetSum_le fun m hm' => ?_
    have hdeg : m.degree ≤ N := (le_totalDegree hm').trans hf
    change ((coeff m f) • wordCoeffs M c (w m) a).totalDegree ≤ D*(N+1)
    rw [MvPolynomial.smul_eq_C_mul]
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    apply (wordCoeffs_degree M c hcD hmD _ _).trans
    rw [hLen m]
    exact Nat.mul_le_mul_left D (Nat.add_le_add_right hdeg 1)

#print axioms bounded_poly_coefficients
end AD470.PrivateDimension

noncomputable section
open MvPolynomial
namespace AD470.PrivateDimension

theorem polynomial_degree_rank (k : Type*) [Field k] (s m : ℕ) :
    Module.finrank k (restrictTotalDegree (Fin s) k m) ≤ (m+1)^s := by
  classical
  let S : Set (Fin s →₀ ℕ) := {a | ∀ i, a i ≤ m}
  let f : S → (Fin s → Fin (m+1)) :=
    fun a i => ⟨a.val i, Nat.lt_succ_of_le (a.property i)⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun h i)
  letI : Finite S := Finite.of_injective f hf
  letI : Fintype S := Fintype.ofFinite S
  have hc := Fintype.card_le_of_injective f hf
  have hr := Module.finrank_eq_card_basis (basisRestrictSupport k S)
  change Module.finrank k (restrictDegree (Fin s) k m) = Fintype.card S at hr
  have hle := Submodule.finrank_mono (restrictTotalDegree_le_restrictDegree (Fin s) k m)
  rw [hr] at hle
  exact hle.trans (by simpa using hc)
#print axioms polynomial_degree_rank
end AD470.PrivateDimension

namespace AD470.PrivateDimension
open MvPolynomial
open scoped BigOperators
variable {k R ι : Type*} [Field k] [CommRing R] [Algebra k R] [Fintype ι]

theorem mapped_filtration_rank (s : ℕ) (g : MvPolynomial (Fin s) k →ₐ[k] R)
    (hfin : g.Finite) (φ : MvPolynomial ι k →ₐ[k] R) :
    ∃ C : ℕ, ∀ N,
      Module.finrank k ((restrictTotalDegree ι k N).map φ.toLinearMap) ≤ C*(N+1)^s := by
  classical
  obtain ⟨S,c,M,D,hc,hm,hcD,hmD⟩ := normalization_matrices g hfin (fun i => φ (X i))
  let e : S → R := Subtype.val
  refine ⟨S.card*(D+1)^s,?_⟩
  intro N
  let A := restrictTotalDegree (Fin s) k (D*(N+1))
  let F : (S → A) →ₗ[k] R :=
    (evalVecLinear g e).comp (LinearMap.pi fun a => A.subtype.comp (LinearMap.proj a))
  have hincl : (restrictTotalDegree ι k N).map φ.toLinearMap ≤ LinearMap.range F := by
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨v,hv,hdegree⟩ := bounded_poly_coefficients g e φ M c hc hm hcD hmD p
      ((mem_restrictTotalDegree ι N p).mp hp)
    refine ⟨fun a => ⟨v a,(mem_restrictTotalDegree (Fin s) _ _).mpr (hdegree a)⟩,?_⟩
    change evalVecLinear g e v = φ p
    simpa only [evalVecLinear_apply] using hv
  calc
    _ ≤ Module.finrank k (LinearMap.range F) := Submodule.finrank_mono hincl
    _ ≤ Module.finrank k (S → A) := LinearMap.finrank_range_le F
    _ = S.card * Module.finrank k A := by rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; rfl
    _ ≤ S.card * (D*(N+1)+1)^s := Nat.mul_le_mul_left _ (polynomial_degree_rank k s _)
    _ ≤ S.card * ((D+1)*(N+1))^s := by
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left
      rw [Nat.add_mul, one_mul]
      exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le N)) _
    _ = _ := by rw [Nat.mul_pow, Nat.mul_assoc]
#print axioms mapped_filtration_rank
end AD470.PrivateDimension

noncomputable section
open MvPolynomial
open scoped BigOperators
namespace AD470.DAGrade
variable {d : ℕ}

def tuplePoly (I : Ideal (Poly d)) (N : ℕ) :
    (∀ n : Fin N, ↥(quotientBlock I n.val)) →ₗ[ℂ] Poly d :=
  ∑ n : Fin N, (grade d n.val).subtype.comp
    ((coordEquiv d n.val).symm.toLinearMap.comp
      ((quotientBlock I n.val).subtype.comp (LinearMap.proj n)))

theorem tuplePoly_apply (I : Ideal (Poly d)) (N : ℕ) (x : ∀ n : Fin N, ↥(quotientBlock I n.val)) :
    tuplePoly I N x = ∑ n : Fin N, ((coordEquiv d n.val).symm (x n).val).val := by
  simp [tuplePoly, LinearMap.sum_apply]

private theorem component_of_hom {f : Poly d} {n : ℕ} (h : f.IsHomogeneous n) (m : ℕ) :
    homogeneousComponent m f = if n = m then f else 0 := by
  apply MvPolynomial.ext
  intro a
  rw [coeff_homogeneousComponent]
  by_cases hm : n=m
  · subst m
    simp only [if_pos rfl]
    split_ifs with ha
    · rfl
    · exact (h.coeff_eq_zero ha).symm
  · rw [if_neg hm, coeff_zero]
    split_ifs with ha
    · exact h.coeff_eq_zero (fun e => hm (e.symm.trans ha))
    · rfl

theorem tuplePoly_component (I : Ideal (Poly d)) (N : ℕ)
    (x : ∀ n : Fin N, ↥(quotientBlock I n.val)) (n : Fin N) :
    homogeneousComponent n.val (tuplePoly I N x) =
      ((coordEquiv d n.val).symm (x n).val).val := by
  classical
  rw [tuplePoly_apply, map_sum, Finset.sum_eq_single n]
  · rw [component_of_hom ((coordEquiv d n.val).symm (x n).val).property,if_pos rfl]
  · intro j _ hj
    rw [component_of_hom ((coordEquiv d j.val).symm (x j).val).property,
      if_neg (fun e => hj (Fin.ext e))]
  · simp

theorem tuplePoly_mem_filtration (I : Ideal (Poly d)) (N : ℕ)
    (x : ∀ n : Fin N, ↥(quotientBlock I n.val)) :
    tuplePoly I N x ∈ restrictTotalDegree (Fin d) ℂ N := by
  rw [mem_restrictTotalDegree, tuplePoly_apply]
  refine totalDegree_finsetSum_le fun n _ => ?_
  exact (((coordEquiv d n.val).symm (x n).val).property.totalDegree_le).trans n.isLt.le

def quotientFiltration (I : Ideal (Poly d)) (N : ℕ) :=
  (restrictTotalDegree (Fin d) ℂ N).map (Ideal.Quotient.mkₐ ℂ I).toLinearMap

def tupleQuot (I : Ideal (Poly d)) (N : ℕ) :
    (∀ n : Fin N, ↥(quotientBlock I n.val)) →ₗ[ℂ] quotientFiltration I N :=
  ((Ideal.Quotient.mkₐ ℂ I).toLinearMap.comp (tuplePoly I N)).codRestrict
    (quotientFiltration I N) (fun x => ⟨_,tuplePoly_mem_filtration I N x,rfl⟩)

theorem tupleQuot_inj (I : Ideal (Poly d)) (hI : Graded I) (N : ℕ) :
    Function.Injective (tupleQuot I N) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have hz : Ideal.Quotient.mk I (tuplePoly I N x) = 0 :=
    congrArg Subtype.val hx
  have hf := Ideal.Quotient.eq_zero_iff_mem.mp hz
  funext n
  apply Subtype.ext
  have hm := hI _ hf n.val
  rw [tuplePoly_component] at hm
  let y := (coordEquiv d n.val).symm (x n).val
  have hy : repr d n.val y.val = (x n).val :=
    (coordEquiv d n.val).apply_symm_apply (x n).val
  have hi := repr_mem I n.val y.val hm y.property
  rw [hy] at hi
  have hb : (x n).val ∈ idealBlock I n.val ⊓ (idealBlock I n.val)ᗮ :=
    ⟨hi,(x n).property⟩
  rwa [Submodule.inf_orthogonal_eq_bot,Submodule.mem_bot] at hb

theorem quotient_first_ranks_le_filtration (I : Ideal (Poly d)) (hI : Graded I) (N : ℕ) :
    (∑ n : Fin N, Module.finrank ℂ ↥(quotientBlock I n.val)) ≤
      Module.finrank ℂ (quotientFiltration I N) := by
  let S := restrictTotalDegree (Fin d) ℂ N
  let G : S →ₗ[ℂ] quotientFiltration I N :=
    ((Ideal.Quotient.mkₐ ℂ I).toLinearMap.comp S.subtype).codRestrict
      (quotientFiltration I N) (fun x => ⟨x.val,x.property,rfl⟩)
  have hG : Function.Surjective G := by
    intro x
    obtain ⟨p,hp,e⟩ := x.property
    exact ⟨⟨p,hp⟩,Subtype.ext e⟩
  letI : FiniteDimensional ℂ (quotientFiltration I N) :=
    FiniteDimensional.of_surjective G hG
  rw [← Module.finrank_pi_fintype]
  exact LinearMap.finrank_le_finrank_of_injective (tupleQuot_inj I hI N)

#print axioms tupleQuot_inj
#print axioms quotient_first_ranks_le_filtration
end AD470.DAGrade

namespace AD470.DAGrade
open MvPolynomial
open scoped BigOperators
variable {d : ℕ}
theorem quotient_poly_growth_from_finite (I : Ideal (Poly d)) (hI : Graded I) (s : ℕ)
    (g : MvPolynomial (Fin s) ℂ →ₐ[ℂ] (Poly d ⧸ I)) (hfin : g.Finite) :
    ∃ C : ℕ, ∀ N, (∑ n : Fin N, Module.finrank ℂ ↥(quotientBlock I n.val)) ≤ C*(N+1)^s := by
  obtain ⟨C,hC⟩ := AD470.PrivateDimension.mapped_filtration_rank s g hfin (Ideal.Quotient.mkₐ ℂ I)
  exact ⟨C,fun N => (quotient_first_ranks_le_filtration I hI N).trans (hC N)⟩

theorem quotient_poly_growth (I : Ideal (Poly d)) (hI : Graded I) (hp : I ≠ ⊤) :
    ∃ s, ∃ g : MvPolynomial (Fin s) ℂ →ₐ[ℂ] (Poly d ⧸ I),
      Function.Injective g ∧ g.Finite ∧
      ∃ C : ℕ, ∀ N, (∑ n : Fin N, Module.finrank ℂ ↥(quotientBlock I n.val)) ≤ C*(N+1)^s := by
  letI := Ideal.Quotient.nontrivial hp
  letI := Algebra.FiniteType.of_surjective (Algebra.FiniteType.mvPolynomial ℂ (Fin d))
    (Ideal.Quotient.mkₐ ℂ I) (Ideal.Quotient.mkₐ_surjective ℂ I)
  obtain ⟨s,g,hinj,hfin⟩ := exists_finite_inj_algHom_of_fg ℂ (Poly d ⧸ I)
  exact ⟨s,g,hinj,hfin,quotient_poly_growth_from_finite I hI s g hfin⟩
#print axioms quotient_poly_growth
end AD470.DAGrade

noncomputable section
namespace AD470.PrivateDimension
open Order
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]

theorem lift_prime_chain (h : Function.Injective (algebraMap A B))
    (p : LTSeries (PrimeSpectrum A)) :
    ∃ q : LTSeries (PrimeSpectrum B), q.length = p.length ∧
      q.last.asIdeal.comap (algebraMap A B) = p.last.asIdeal := by
  let P := p.last.asIdeal
  letI : P.IsPrime := p.last.isPrime
  by_cases hz : p.length = 0
  · have hk : (⊥ : Ideal B).comap (algebraMap A B) ≤ P := by
      rw [← RingHom.ker_eq_comap_bot, (RingHom.ker_eq_bot_iff_eq_zero _).mpr (fun x e => h (e.trans (map_zero _).symm))]
      exact bot_le
    obtain ⟨Q,_,hp,hq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P ⊥ hk
    refine ⟨RelSeries.singleton _ (⟨Q,hp⟩ : PrimeSpectrum B), ?_, ?_⟩
    · simp [hz]
    · simpa using hq
  · obtain ⟨q,hl,hq⟩ := lift_prime_chain h p.eraseLast
    have hs := p.eraseLast_last_rel_last hz
    have hc : q.last.asIdeal.comap (algebraMap A B) ≤ P := by
      rw [hq]
      exact hs.le
    obtain ⟨Q,hQ,hP,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P q.last.asIdeal hc
    let x : PrimeSpectrum B := ⟨Q,hP⟩
    have hlt : q.last < x := lt_of_le_of_ne hQ (fun e => by
      have heq := congrArg (fun x : PrimeSpectrum B => x.asIdeal.comap (algebraMap A B)) e
      exact hs.ne (PrimeSpectrum.ext (hq.symm.trans (heq.trans he))))
    refine ⟨q.snoc x hlt, ?_, ?_⟩
    · simp [hl]
      omega
    · simpa using he
termination_by p.length
decreasing_by simp; omega

theorem integral_dim_lower (h : Function.Injective (algebraMap A B)) :
    ringKrullDim A ≤ ringKrullDim B := by
  unfold ringKrullDim Order.krullDim
  refine iSup_le fun p => ?_
  obtain ⟨q,hl,_⟩ := lift_prime_chain h p
  exact le_iSup_of_le q (by rw [hl])

#print axioms integral_dim_lower
end AD470.PrivateDimension

namespace AD470.PrivateDimension
open scoped ENat
theorem normalization_exponent_le_krull {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    (s : ℕ) (g : MvPolynomial (Fin s) k →ₐ[k] R) (hi : Function.Injective g)
    (hf : g.Finite) : (s : WithBot ℕ∞) ≤ ringKrullDim R := by
  letI : Algebra (MvPolynomial (Fin s) k) R := g.toRingHom.toAlgebra
  letI : Module.Finite (MvPolynomial (Fin s) k) R := hf
  have h₁ : (s : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin s) k) := by
    simpa [ringKrullDim_eq_zero_of_field] using
      (ringKrullDim_add_natCard_le_ringKrullDim_mvPolynomial (R := k) (Fin s))
  exact h₁.trans (integral_dim_lower hi)
#print axioms normalization_exponent_le_krull
end AD470.PrivateDimension

noncomputable section
namespace AD470.PrivateDimension
open Order

theorem radical_quotient_dim {R : Type*} [CommRing R] (I : Ideal R) :
    ringKrullDim (R ⧸ I) = ringKrullDim (R ⧸ I.radical) := by
  let f : (R ⧸ I) →+* (R ⧸ I.radical) := Ideal.Quotient.factor Ideal.le_radical
  have hs : Function.Surjective f := Ideal.Quotient.factor_surjective _
  apply le_antisymm _ (ringKrullDim_le_of_surjective f hs)
  apply krullDim_le_of_strictComono_and_surj (PrimeSpectrum.comap f)
  · intro a b hab
    have hA : a.asIdeal.comap f < b.asIdeal.comap f := hab
    apply lt_of_le_of_ne ((Ideal.comap_le_comap_iff_of_surjective f hs _ _).mp hA.le)
    intro he
    exact hab.ne (congrArg (PrimeSpectrum.comap f) (PrimeSpectrum.ext he))
  · rw [← Set.range_eq_univ, PrimeSpectrum.range_comap_of_surjective _ f hs]
    apply Set.eq_univ_of_forall
    intro a
    rw [PrimeSpectrum.mem_zeroLocus]
    intro y hy
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    have hx : x ∈ I.radical := by
      change f (Ideal.Quotient.mk I x) = 0 at hy
      exact Ideal.Quotient.eq_zero_iff_mem.mp hy
    have hI : I ≤ a.asIdeal.comap (Ideal.Quotient.mk I) := by
      intro z hz
      change Ideal.Quotient.mk I z ∈ a.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz]
      exact a.asIdeal.zero_mem
    exact (Ideal.IsPrime.radical_le_iff (inferInstance : (a.asIdeal.comap (Ideal.Quotient.mk I)).IsPrime)).mpr hI hx

theorem variety_quotient_dim (d : ℕ) (I : Ideal (MvPolynomial (Fin d) ℂ)) :
    ringKrullDim (MvPolynomial (Fin d) ℂ ⧸ I) =
      ringKrullDim (MvPolynomial (Fin d) ℂ ⧸ MvPolynomial.vanishingIdeal (MvPolynomial.zeroLocus I)) := by
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical]
  exact radical_quotient_dim I

#print axioms variety_quotient_dim
end AD470.PrivateDimension

namespace AD470.DAGrade
open MvPolynomial
open scoped BigOperators ENat
variable {d : ℕ}

theorem geometric_quotient_poly_growth (I : Ideal (Poly d)) (hI : Graded I) (hp : I ≠ ⊤) :
    ∃ s C : ℕ,
      (s : WithBot ℕ∞) ≤ ringKrullDim (Poly d ⧸ vanishingIdeal (zeroLocus I)) ∧
      ∀ N, (∑ n : Fin N, Module.finrank ℂ ↥(quotientBlock I n.val)) ≤ C*(N+1)^s := by
  obtain ⟨s,g,hinj,hfin,C,hC⟩ := quotient_poly_growth I hI hp
  refine ⟨s,C,?_,hC⟩
  rw [← AD470.PrivateDimension.variety_quotient_dim d I]
  exact AD470.PrivateDimension.normalization_exponent_le_krull s g hinj hfin
#print axioms geometric_quotient_poly_growth
end AD470.DAGrade


noncomputable section
open scoped InnerProductSpace
namespace AD470.PrivateSchatten
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

def singularBasis (T : E →L[ℂ] E) : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E :=
  (LinearMap.isSymmetric_adjoint_mul_self T.toLinearMap).eigenvectorBasis rfl

def singularValue (T : E →L[ℂ] E) (i : Fin (Module.finrank ℂ E)) :=
  ‖T (singularBasis T i)‖

theorem singular_gram (T : E →L[ℂ] E) (i : Fin (Module.finrank ℂ E)) :
    (LinearMap.adjoint T.toLinearMap * T.toLinearMap) (singularBasis T i) =
      ((singularValue T i ^ 2 : ℝ) : ℂ) • singularBasis T i := by
  let h := LinearMap.isSymmetric_adjoint_mul_self T.toLinearMap
  let v := singularBasis T i
  have hv : ‖v‖ = 1 := (singularBasis T).orthonormal.norm_eq_one i
  have hE : (LinearMap.adjoint T.toLinearMap * T.toLinearMap) v =
      (h.eigenvalues rfl i : ℂ) • v := h.apply_eigenvectorBasis rfl i
  have hg : ⟪v, (LinearMap.adjoint T.toLinearMap * T.toLinearMap) v⟫_ℂ =
      ((‖T v‖ ^ 2 : ℝ) : ℂ) := by
    rw [Module.End.mul_apply, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    exact (Complex.ofReal_pow _ _).symm
  rw [hE, inner_smul_right, inner_self_eq_norm_sq_to_K, hv] at hg
  simp only [one_pow, RCLike.ofReal_one, mul_one] at hg
  change _ = ((‖T v‖ ^ 2 : ℝ) : ℂ) • v
  rw [hE,hg]

theorem singular_le (T : E →L[ℂ] E) (i : Fin (Module.finrank ℂ E)) :
    singularValue T i ≤ ‖T‖ := by
  have h := T.le_opNorm (singularBasis T i)
  rw [(singularBasis T).orthonormal.norm_eq_one i,mul_one] at h
  exact h
#print axioms singular_gram
#print axioms singular_le
end AD470.PrivateSchatten

namespace AD470.PrivateSchatten
open scoped ENNReal InnerProductSpace
open ContinuousLinearMap Submodule
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)]
  [∀ n, CompleteSpace (E n)] [∀ n, FiniteDimensional ℂ (E n)]
abbrev Indices (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)] :=
  Σ n, Fin (Module.finrank ℂ (E n))

def globalVec (B : ∀ n, E n →L[ℂ] E n) (a : Indices E) : lp E 2 :=
  lp.single 2 a.1 (singularBasis (B a.1) a.2)

omit [∀ n, CompleteSpace (E n)] in
theorem globalVec_orthonormal (B : ∀ n, E n →L[ℂ] E n) : Orthonormal ℂ (globalVec B) := by
  classical
  apply orthonormal_iff_ite.mpr
  rintro ⟨n,i⟩ ⟨m,j⟩
  change ⟪lp.single 2 n (singularBasis (B n) i), lp.single 2 m (singularBasis (B m) j)⟫_ℂ = _
  rw [lp.inner_single_left]
  by_cases h : n=m
  · subst m
    rw [lp.single_apply_self, orthonormal_iff_ite.mp (singularBasis (B n)).orthonormal]
    simp
  · rw [lp.single_apply_ne _ _ _ h, inner_zero_right, if_neg]
    exact fun e => h (congrArg Sigma.fst e)

omit [∀ n, CompleteSpace (E n)] in
theorem globalVec_orthogonal_bot (B : ∀ n, E n →L[ℂ] E n) :
    (Submodule.span ℂ (Set.range (globalVec B)))ᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  rw [Submodule.mem_bot]
  ext n
  change x n = 0
  apply (singularBasis (B n)).repr.injective
  ext i
  rw [(singularBasis (B n)).repr_apply_apply, map_zero]
  change ⟪singularBasis (B n) i, x n⟫_ℂ = 0
  have hm : globalVec B ⟨n,i⟩ ∈ Submodule.span ℂ (Set.range (globalVec B)) :=
    Submodule.subset_span (Set.mem_range_self _)
  have hz := Submodule.inner_right_of_mem_orthogonal hm hx
  change ⟪lp.single 2 n (singularBasis (B n) i), x⟫_ℂ = 0 at hz
  rwa [lp.inner_single_left] at hz

def globalBasis (B : ∀ n, E n →L[ℂ] E n) : HilbertBasis (Indices E) ℂ (lp E 2) :=
  HilbertBasis.mkOfOrthogonalEqBot (globalVec_orthonormal B) (globalVec_orthogonal_bot B)

theorem globalBasis_apply (B : ∀ n, E n →L[ℂ] E n) (i : Indices E) :
    globalBasis B i = globalVec B i := by
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (globalVec_orthonormal B)
    (globalVec_orthogonal_bot B)) i

omit [∀ n, CompleteSpace (E n)] [∀ n, FiniteDimensional ℂ (E n)] in
theorem diagonal_single (T : lp E 2 →L[ℂ] lp E 2) (B : ∀ n, E n →L[ℂ] E n)
    (hT : ∀ x n, T x n = B n (x n)) (n : ℕ) (x : E n) :
    T (lp.single 2 n x) = lp.single 2 n (B n x) := by
  ext m
  rw [hT]
  by_cases h : m=n
  · subst m
    simp only [lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ h, map_zero]

omit [∀ n, FiniteDimensional ℂ (E n)] in
theorem gram_coordinate (T : lp E 2 →L[ℂ] lp E 2) (B : ∀ n, E n →L[ℂ] E n)
    (hT : ∀ x n, T x n = B n (x n)) (x : lp E 2) (n : ℕ) :
    adjoint T (T x) n = adjoint (B n) (B n (x n)) := by
  apply ext_inner_left ℂ
  intro y
  rw [← lp.inner_single_left, ContinuousLinearMap.adjoint_inner_right, diagonal_single T B hT,
    lp.inner_single_left, ContinuousLinearMap.adjoint_inner_right, hT]

theorem global_gram (T : lp E 2 →L[ℂ] lp E 2) (B : ∀ n, E n →L[ℂ] E n)
    (hT : ∀ x n, T x n = B n (x n)) (i : Indices E) :
    adjoint T (T (globalBasis B i)) =
      ((singularValue (B i.1) i.2 ^ 2 : ℝ) : ℂ) • globalBasis B i := by
  rw [globalBasis_apply]
  ext m
  rw [gram_coordinate T B hT]
  simp only [globalVec]
  rw [← lp.single_smul]
  by_cases h : m=i.1
  · subst m
    rw [lp.single_apply_self, lp.single_apply_self]
    exact singular_gram (B i.1) i.2
  · rw [lp.single_apply_ne _ _ _ h,lp.single_apply_ne _ _ _ h,map_zero,map_zero]

#print axioms globalBasis
#print axioms global_gram
end AD470.PrivateSchatten

noncomputable section
open scoped BigOperators
namespace AD470.PrivateSchatten

theorem cumulative_summable (s : ℕ) (p C B : ℝ) (hp : (s:ℝ) < p)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (r : ℕ → ℕ)
    (v : ∀ n, Fin (r n) → ℝ)
    (hr : ∀ N, (∑ n ∈ Finset.range N, (r n : ℝ)) ≤ C*((N:ℝ)+1)^s)
    (hv0 : ∀ n i, 0 ≤ v n i)
    (hv : ∀ n i, v n i ≤ B/((n:ℝ)+1)) :
    Summable (fun n => ∑ i : Fin (r n), (v n i)^p) := by
  let f (n : ℕ) := ∑ i : Fin (r n), (v n i)^p
  have hp0 : 0 ≤ p := (Nat.cast_nonneg s).trans hp.le
  have hf (n : ℕ) : 0 ≤ f n := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hv0 n i) _
  let u (k : ℕ) : ℕ := 2^k-1
  have hu (k : ℕ) : u k + 1 = 2^k := Nat.sub_add_cancel (Nat.one_le_two_pow (n := k))
  have hum (k : ℕ) : u k ≤ u (k+1) := by
    have hh : (2:ℕ)^k ≤ 2^(k+1) := pow_right_mono₀ (by decide) (Nat.le_succ k)
    rw [← hu k, ← hu (k+1)] at hh
    omega
  let g (k : ℕ) : ℝ := C * (2:ℝ)^s * B^p * ((2:ℝ)^((s:ℝ)-p))^k
  have hg (k : ℕ) : 0 ≤ g k := by dsimp [g]; positivity
  have hgs : Summable g := by
    apply Summable.mul_left
    apply summable_geometric_of_lt_one
    · positivity
    · exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hp)
  have hband (k : ℕ) : (∑ n ∈ Finset.Ico (u k) (u (k+1)), f n) ≤ g k := by
    have ha (n : ℕ) (hn : n ∈ Finset.Ico (u k) (u (k+1))) :
        ((2:ℝ)^k) ≤ (n:ℝ)+1 := by
      have hh : (2:ℕ)^k ≤ n+1 := (hu k).symm.trans_le
        (Nat.add_le_add_right (Finset.mem_Ico.mp hn).1 1)
      exact_mod_cast hh
    have hb (n : ℕ) (hn : n ∈ Finset.Ico (u k) (u (k+1))) :
        f n ≤ (r n:ℝ)*(B/(2:ℝ)^k)^p := by
      unfold f
      calc
        _ ≤ ∑ _i : Fin (r n), (B/(2:ℝ)^k)^p := by
          refine Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (hv0 n i) ?_ hp0
          exact (hv n i).trans (div_le_div_of_nonneg_left hB (by positivity) (ha n hn))
        _ = _ := by simp
    have hsub : Finset.Ico (u k) (u (k+1)) ⊆ Finset.range (u (k+1)) := by
      intro n hn
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2
    have hrc : (∑ n ∈ Finset.Ico (u k) (u (k+1)), (r n:ℝ)) ≤
          C*((2:ℝ)^(k+1))^s := by
      have he : (u (k+1):ℝ)+1 = (2:ℝ)^(k+1) := by exact_mod_cast hu (k+1)
      calc
        _ ≤ ∑ n ∈ Finset.range (u (k+1)), (r n:ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ _ := by simpa only [he] using hr (u (k+1))
    calc
      _ ≤ ∑ n ∈ Finset.Ico (u k) (u (k+1)), (r n : ℝ)*(B/(2:ℝ)^k)^p :=
        Finset.sum_le_sum hb
      _ ≤ (C*((2:ℝ)^(k+1))^s)*(B/(2:ℝ)^k)^p := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hrc (Real.rpow_nonneg (by positivity) _)
      _ = g k := by
        have heq : ((2:ℝ)^s)^k / ((2:ℝ)^k)^p = ((2:ℝ)^((s:ℝ)-p))^k := by
          rw [← Real.rpow_natCast_mul (by norm_num : 0 ≤ (2:ℝ)) k p, mul_comm (k:ℝ) p,
            Real.rpow_mul_natCast (by norm_num : 0 ≤ (2:ℝ)), ← div_pow,
            ← Real.rpow_natCast (2:ℝ) s, ← Real.rpow_sub (by norm_num : 0 < (2:ℝ))]
        rw [pow_succ (2:ℝ) k, mul_pow, pow_right_comm (2:ℝ) k s,
          Real.div_rpow hB (by positivity)]
        calc
          _ = C*(2:ℝ)^s*B^p*(((2:ℝ)^s)^k / ((2:ℝ)^k)^p) := by ring
          _ = g k := by rw [heq]
  have hpartial (k : ℕ) : (∑ n ∈ Finset.range (u k), f n) ≤ ∑ j ∈ Finset.range k, g j := by
    induction k with
    | zero => simp [u]
    | succ k ih =>
      rw [← Finset.sum_range_add_sum_Ico f (hum k), Finset.sum_range_succ]
      exact add_le_add ih (hband k)
  apply summable_of_sum_range_le hf
  intro N
  have hN : N ≤ u N := by
    have hh : N < 2^N := Nat.lt_two_pow_self
    rw [← hu N] at hh
    omega
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN)
      (fun i _ _ => hf i)).trans ((hpartial N).trans
      (hgs.sum_le_tsum (Finset.range N) (fun i _ => hg i)))
#print axioms cumulative_summable
end AD470.PrivateSchatten

namespace AD470.PrivateSchatten
open scoped ENNReal BigOperators InnerProductSpace
open ContinuousLinearMap

/-- On a Hilbert space, the nonnegative square roots of the Gram eigenvalues,
counted in a complete orthonormal eigenbasis, are the singular values. -/
def HasSummableSingularValues (p : ℝ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) : Prop :=
  ∃ (J : Type) (b : HilbertBasis J ℂ H) (σ : J → ℝ),
    (∀ i, 0 ≤ σ i) ∧
    (∀ i, adjoint T (T (b i)) = ((σ i ^ 2 : ℝ) : ℂ) • b i) ∧
    Summable (fun i => (σ i)^p)

variable {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)]
  [∀ n, CompleteSpace (E n)] [∀ n, FiniteDimensional ℂ (E n)]

theorem graded_endpoint (T : lp E 2 →L[ℂ] lp E 2) (B : ∀ n, E n →L[ℂ] E n)
    (hT : ∀ x n, T x n = B n (x n)) {s C : ℕ} {D p : ℝ} (hD : 0 ≤ D)
    (hp : (s:ℝ) < p)
    (hr : ∀ N, (∑ n : Fin N, Module.finrank ℂ (E n.val)) ≤ C*(N+1)^s)
    (hB : ∀ n, ‖B n‖ ≤ D/((n:ℝ)+1)) :
    HasSummableSingularValues p T := by
  let σ (i : Indices E) := singularValue (B i.1) i.2
  have hv0 (i : Indices E) : 0 ≤ σ i := norm_nonneg _
  refine ⟨Indices E,globalBasis B,σ,hv0,global_gram T B hT,?_⟩
  apply (summable_sigma_of_nonneg (fun i => Real.rpow_nonneg (hv0 i) p)).mpr
  refine ⟨fun n => hasSum_fintype _ |>.summable,?_⟩
  simp only [tsum_fintype]
  apply cumulative_summable s p (C:ℝ) D hp (Nat.cast_nonneg C) hD
  · intro N
    have hn := hr N
    rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => Module.finrank ℂ (E n))] at hn
    exact_mod_cast hn
  · exact fun n i => hv0 ⟨n,i⟩
  · exact fun n i => (singular_le (B n) i).trans (hB n)
#print axioms graded_endpoint
end AD470.PrivateSchatten

namespace AD470.DAGrade
open MvPolynomial ContinuousLinearMap
open scoped ENNReal ENat BigOperators
variable {d : ℕ}

def qComm (I : Ideal (Poly d)) (i j : Fin d) :=
  @AD470.PrivateShift.globalComm (QFamily I)
    (fun n => inferInstanceAs (NormedAddCommGroup (QFamily I n)))
    (fun n => inferInstanceAs (InnerProductSpace ℂ (QFamily I n)))
    (fun n => Submodule.instOrthogonalCompleteSpace (idealBlock I n))
    (private_quotient_block_shift I i) (private_quotient_block_shift I j)
    (private_quotient_block_shift_norm I i) (private_quotient_block_shift_norm I j)

def qComm_endpoint_of_growth (hd : 0<d) (I : Ideal (Poly d)) (hproper : I ≠ ⊤)
    (hI : Graded I) (i j : Fin d) {s C : ℕ} {p : ℝ} (hp : (s:ℝ) < p)
    (hr : ∀ N, (∑ n : Fin N, Module.finrank ℂ (QFamily I n.val)) ≤ C*(N+1)^s) :=
  @AD470.PrivateSchatten.graded_endpoint (QFamily I)
    (fun n => inferInstanceAs (NormedAddCommGroup (QFamily I n)))
    (fun n => inferInstanceAs (InnerProductSpace ℂ (QFamily I n)))
    (fun n => Submodule.instOrthogonalCompleteSpace (idealBlock I n))
    (fun n => inferInstanceAs (FiniteDimensional ℂ (QFamily I n)))
    (qComm I i j) (qBlockComm I i j) (private_global_commutator_apply I i j)
    s C (2+private_uniform_K hd I hproper hI) p
    (add_nonneg (by norm_num) (Classical.choose_spec (uniform_defect hd I hproper hI)).1)
    hp hr (qBlockComm_bound hd I hproper hI i j)

private theorem exponent_le_bound {s r : ℕ} {D : WithBot ℕ∞}
    (hs : (s : WithBot ℕ∞) ≤ D) (hr : D ≤ (r : WithBot ℕ∞)) : s ≤ r := by
  exact_mod_cast hs.trans hr

def homogeneous_quotient_schatten (I : Ideal (Poly d)) (hproper : I ≠ ⊤) (hI : Graded I)
    (r : ℕ) (hr : ringKrullDim (Poly d ⧸ vanishingIdeal (zeroLocus I)) ≤ (r : WithBot ℕ∞))
    (p : ℝ) (hp : (r:ℝ) < p) (i j : Fin d) :=
  let hd : 0<d := Nat.zero_lt_of_lt i.isLt
  let hg := geometric_quotient_poly_growth I hI hproper
  let s := Classical.choose hg
  let hs := Classical.choose_spec hg
  let C := Classical.choose hs
  let hC := Classical.choose_spec hs
  have hsr : s ≤ r := exponent_le_bound hC.1 hr
  have hp' : (s:ℝ) < p := (Nat.cast_le.mpr hsr).trans_lt hp
  And.intro (qGlobalCompact hd I hproper hI i j)
    (qComm_endpoint_of_growth hd I hproper hI i j (C := C) hp' hC.2)

#check homogeneous_quotient_schatten
#print axioms homogeneous_quotient_schatten
end AD470.DAGrade
