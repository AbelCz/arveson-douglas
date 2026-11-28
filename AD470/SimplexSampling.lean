import AD470.Sampling
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.RingTheory.MvPolynomial.Basic

/-! A simplex of scaled nonnegative lattice nodes is unisolvent in total
degree j. A top-degree monomial determines a smaller Cartesian product
inside this simplex, where the combinatorial Nullstellensatz supplies a
nonzero evaluation. -/

namespace AD470.SimplexSampling

open scoped BigOperators
open MvPolynomial

/-- A nonzero polynomial of total degree at most j has a nonzero evaluation
on the scaled nonnegative integer simplex, in every finite dimension. -/
theorem exists_nonzero_simplex_eval {k j : ℕ} (t : ℂ) (ht : t ≠ 0)
    (p : MvPolynomial (Fin k) ℂ) (hp : p ≠ 0) (hdeg : p.totalDegree ≤ j) :
    ∃ β : Fin k → ℕ, (∑ i, β i) ≤ j ∧ MvPolynomial.eval (fun i => t * (β i : ℂ)) p ≠ 0 := by
  classical
  have hs : p.support.Nonempty := Finsupp.support_nonempty_iff.mpr hp
  obtain ⟨α, ha, htop⟩ := Finset.exists_mem_eq_sup p.support hs (fun a => a.sum fun _ n => n)
  have hα : p.totalDegree = α.degree := htop
  let point (n : ℕ) : ℂ := t * n
  have hi : Function.Injective point := by
    intro a b hab
    exact Nat.cast_injective (mul_left_cancel₀ ht hab)
  let box (i : Fin k) := (Finset.range (α i + 1)).image point
  have hbox (i : Fin k) : α i < (box i).card := by
    simp [box, Finset.card_image_of_injective _ hi]
  obtain ⟨x, hx, hxne⟩ := MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero
    p α (MvPolynomial.mem_support_iff.mp ha) hα box hbox
  have hex (i : Fin k) : ∃ b : ℕ, b ≤ α i ∧ point b = x i := by
    obtain ⟨b, hb, hbx⟩ := Finset.mem_image.mp (hx i)
    exact ⟨b, Nat.le_of_lt_succ (Finset.mem_range.mp hb), hbx⟩
  choose β hβ heval using hex
  refine ⟨β, ?_, ?_⟩
  · calc
      ∑ i, β i ≤ ∑ i, α i := Finset.sum_le_sum fun i _ => hβ i
      _ = α.degree := by change _ = α.sum fun _ n => n; rw [Finsupp.sum_fintype]; simp
      _ ≤ j := hα.symm.trans_le hdeg
  · have he : (fun i => t * (β i : ℂ)) = x := funext heval
    rwa [he]

/-- Finite index type for the simplex with total occupation at most j. -/
abbrev Grid (k j : ℕ) := {β : Fin k → Fin (j + 1) // (∑ i, (β i).val) ≤ j}

/-- Coordinates of a grid node with common nonzero dilation t. -/
def node {k j : ℕ} (t : ℂ) (β : Grid k j) (i : Fin k) : ℂ := t * ((β.val i).val : ℂ)

noncomputable abbrev Polys (k j : ℕ) := MvPolynomial.restrictTotalDegree (Fin k) ℂ j

/-- The evaluation map on the actual bounded-degree polynomial subspace. -/
noncomputable def evaluation (k j : ℕ) (t : ℂ) : Polys k j →ₗ[ℂ] (Grid k j → ℂ) :=
  LinearMap.pi fun β => (MvPolynomial.aeval (node t β)).toLinearMap.comp (Polys k j).subtype

theorem evaluation_injective {k j : ℕ} (t : ℂ) (ht : t ≠ 0) :
    Function.Injective (evaluation k j t) := by
  classical
  intro p q he
  by_contra hpq
  have hne : (p - q : Polys k j).val ≠ 0 := by
    intro hz
    exact hpq (sub_eq_zero.mp (Subtype.ext hz : p - q = 0))
  have hd := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp (p - q).property
  obtain ⟨β, hβ, hn⟩ := exists_nonzero_simplex_eval t ht _ hne hd
  have hbound (i : Fin k) : β i ≤ j :=
    (Finset.single_le_sum (fun i _ => Nat.zero_le (β i)) (Finset.mem_univ i)).trans hβ
  let b : Grid k j := ⟨fun i => ⟨β i, Nat.lt_succ_of_le (hbound i)⟩, hβ⟩
  have hv : (evaluation k j t) (p - q) = 0 := by simp [he]
  have hz := congrFun hv b
  apply hn
  simpa [evaluation, node, b, MvPolynomial.aeval_def] using hz

/-- Exponent associated to a simplex index. -/
noncomputable def exponent {k j : ℕ} (b : Grid k j) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (b.val i).val)

/-- Squared Gaussian norm of the monomial indexed by b. -/
def weight {k j : ℕ} (b : Grid k j) : ℝ := ∏ i, ((b.val i).val.factorial : ℝ)

theorem weight_pos {k j : ℕ} (b : Grid k j) : 0 < weight b :=
  Finset.prod_pos fun _ _ => Nat.cast_pos.mpr (Nat.factorial_pos _)

/-- The factorial coefficient squared norm on the actual polynomial space. -/
noncomputable def factorialNormSq {k j : ℕ} (p : Polys k j) : ℝ :=
  ∑ b : Grid k j, weight b * ‖MvPolynomial.coeff (exponent b) p.val‖ ^ 2

/-- The finite grid-index expression equals the usual factorial coefficient
sum over the polynomial's monomial support. -/
theorem factorialNormSq_eq_support {k j : ℕ} (p : Polys k j) :
    factorialNormSq p = ∑ α ∈ p.val.support,
      (∏ i, ((α i).factorial : ℝ)) * ‖MvPolynomial.coeff α p.val‖ ^ 2 := by
  classical
  let G (α : Fin k →₀ ℕ) := (∏ i, ((α i).factorial : ℝ)) * ‖MvPolynomial.coeff α p.val‖ ^ 2
  have hi : Function.Injective (exponent (k := k) (j := j)) := by
    intro a b hab
    apply Subtype.ext
    funext i
    exact Fin.ext (DFunLike.congr_fun hab i)
  have hs : p.val.support ⊆ (Finset.univ : Finset (Grid k j)).image exponent := by
    intro α ha
    have hsum : ∑ i, α i ≤ j := calc
      ∑ i, α i = α.sum (fun _ n => n) := by rw [Finsupp.sum_fintype]; simp
      _ ≤ _ := (MvPolynomial.le_totalDegree ha).trans
        ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp p.property)
    have hb (i : Fin k) : α i ≤ j :=
      (Finset.single_le_sum (fun i _ => Nat.zero_le (α i)) (Finset.mem_univ i)).trans hsum
    let b : Grid k j := ⟨fun i => ⟨α i, Nat.lt_succ_of_le (hb i)⟩, hsum⟩
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, by ext i; rfl⟩
  calc
    factorialNormSq p = ∑ b : Grid k j, G (exponent b) := rfl
    _ = ∑ α ∈ (Finset.univ : Finset (Grid k j)).image exponent, G α :=
      (Finset.sum_image (fun _ _ _ _ heq => hi heq)).symm
    _ = ∑ α ∈ p.val.support, G α := (Finset.sum_subset hs (fun α _ ha => by
      have hz : MvPolynomial.coeff α p.val = 0 := not_not.mp (fun hn => ha (MvPolynomial.mem_support_iff.mpr hn))
      simp [G, hz])).symm

/-- Weighted monomial coefficients as a concrete Euclidean vector. -/
noncomputable def weightedCoeff {k j : ℕ} : Polys k j →ₗ[ℂ] EuclideanSpace ℂ (Grid k j) :=
  (WithLp.linearEquiv 2 ℂ (Grid k j → ℂ)).symm.toLinearMap.comp
    (LinearMap.pi fun b => ((Real.sqrt (weight b) : ℝ) : ℂ) •
      (MvPolynomial.lcoeff ℂ (exponent b)).comp (Polys k j).subtype)

@[simp] theorem weightedCoeff_apply {k j : ℕ} (p : Polys k j) (b : Grid k j) :
    weightedCoeff p b = (Real.sqrt (weight b) : ℂ) * MvPolynomial.coeff (exponent b) p.val := rfl

theorem norm_weightedCoeff_sq {k j : ℕ} (p : Polys k j) :
    ‖weightedCoeff p‖ ^ 2 = factorialNormSq p := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro b _
  rw [weightedCoeff_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (weight_pos b).le]

theorem weightedCoeff_injective {k j : ℕ} :
    Function.Injective (weightedCoeff (k := k) (j := j)) := by
  classical
  intro p q hpq
  apply Subtype.ext
  apply MvPolynomial.ext
  intro α
  by_cases hd : (∑ i, α i) ≤ j
  · have hb (i : Fin k) : α i ≤ j :=
      (Finset.single_le_sum (fun i _ => Nat.zero_le (α i)) (Finset.mem_univ i)).trans hd
    let b : Grid k j := ⟨fun i => ⟨α i, Nat.lt_succ_of_le (hb i)⟩, hd⟩
    have he : exponent b = α := by ext i; rfl
    have hcb := congrArg (fun v : EuclideanSpace ℂ (Grid k j) => v b) hpq
    simp only [weightedCoeff_apply, he] at hcb
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (weight_pos b)).ne') hcb
  · have hz (r : Polys k j) : MvPolynomial.coeff α r.val = 0 := by
      apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      have hdeg := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp r.property
      have hlt := hdeg.trans_lt (Nat.lt_of_not_ge hd)
      change r.val.totalDegree < α.sum (fun _ n => n)
      rw [Finsupp.sum_fintype]
      · exact hlt
      · intro _
        rfl
    rw [hz p, hz q]

/-- A single positive constant controls the factorial coefficient norm of
every degree-bounded scalar polynomial by its values on the fixed grid. -/
theorem factorial_sampling_bound (k j : ℕ) (t : ℂ) (ht : t ≠ 0) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ p : Polys k j,
      μ ^ 2 * factorialNormSq p ≤ ∑ b, ‖evaluation k j t p b‖ ^ 2 := by
  classical
  let U := (WithLp.linearEquiv 2 ℂ (Grid k j → ℂ)).symm
  let Ev := U.toLinearMap.comp (evaluation k j t)
  have hi : Function.Injective Ev := U.injective.comp (evaluation_injective t ht)
  obtain ⟨R, hR⟩ := Ev.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let T : EuclideanSpace ℂ (Grid k j) →L[ℂ] EuclideanSpace ℂ (Grid k j) :=
    (weightedCoeff.comp R).toContinuousLinearMap
  have hpos : 0 < ‖T‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  refine ⟨(‖T‖ + 1)⁻¹, inv_pos.mpr hpos, ?_⟩
  intro p
  have hrecover : T (Ev p) = weightedCoeff p :=
    congrArg weightedCoeff (LinearMap.congr_fun hR p)
  have hnorm : (‖T‖ + 1)⁻¹ * ‖weightedCoeff p‖ ≤ ‖Ev p‖ := by
    rw [← div_eq_inv_mul, div_le_iff₀ hpos, ← hrecover, mul_comm ‖Ev p‖]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  have hsq := (sq_le_sq₀ (mul_nonneg (inv_nonneg.mpr hpos.le) (norm_nonneg _))
    (norm_nonneg _)).mpr hnorm
  rw [mul_pow, norm_weightedCoeff_sq, PiLp.norm_sq_eq_of_L2] at hsq
  exact hsq

end AD470.SimplexSampling
