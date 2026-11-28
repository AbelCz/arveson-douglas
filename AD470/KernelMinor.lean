import AD470.AdjugateFrame
import AD470.SimplexSampling
import AD470.SamplingMinor

/-! Normalized syzygies at an actual simplex node of a polynomial matrix. -/

noncomputable section
namespace AD470.KernelMinor
open SimplexSampling AdjugateFrame SamplingMinor
open scoped BigOperators

/-- The number of simplex nodes equals the scalar dimension used by the
bounded-kernel estimate. -/
theorem card_grid (k j : ℕ) : Fintype.card (Grid k j) = (k+j).choose k := by
  classical
  let e₁ : Grid k j ≃ {v : Fin k → ℕ // ∑ i, v i ≤ j} := {
    toFun := fun β => ⟨fun i => (β.1 i).val, β.2⟩
    invFun := fun v => ⟨fun i => ⟨v.1 i, Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun a _ => Nat.zero_le (v.1 a)) (Finset.mem_univ i)).trans v.2)⟩, v.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let e := e₁.trans ((addSlack (Fin k) j).trans (Sym.equivNatSumOfFintype (Option (Fin k)) j).symm)
  rw [Fintype.card_congr e, Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_fin,
    show k+1+j-1=k+j by omega, Nat.choose_symm_add]

/-- Determinant polynomial of the indicated coordinate minor of a frame. -/
def minor {k s h : ℕ} (P : Matrix (Fin s) (Fin h) (MvPolynomial (Fin k) ℂ))
    (S : RowSet s h) := (P.submatrix (rows S) id).det

private theorem transfer {k j b s h : ℕ} {t : ℂ}
    (A : Matrix (Fin b) (Fin s) (MvPolynomial (Fin k) ℂ))
    (T : Polys k j →ₗ[ℂ] EuclideanSpace ℂ (Grid k j)) (hT : Function.Injective T)
    (μ : ℝ) (hμ : 0 < μ)
    (hsc : ∀ p : Polys k j, μ ^ 2 * ‖T p‖ ^ 2 ≤ ∑ β, ‖evaluation k j t p β‖ ^ 2)
    (hdim : h * (k+j).choose k < Module.finrank ℂ (boundedKernel A j)) :
    ∃ (β : Grid k j) (P : Matrix (Fin s) (Fin (h+1)) (MvPolynomial (Fin k) ℂ))
      (S : RowSet s (h+1)) (hP : ∀ i a, P i a ∈ Polys k j),
      A * P = 0 ∧ (∀ a, (∑ i, ‖T ⟨P i a, hP i a⟩‖ ^ 2) = 1) ∧
      (μ / Real.sqrt ((k+j).choose k)) ^ (h+1) / Real.sqrt (s.choose (h+1)) ≤
        ‖MvPolynomial.eval (node t β) (minor P S)‖ := by
  classical
  let X := boundedKernel A j
  let W : X →ₗ[ℂ] PiLp 2 (fun _ : Fin s => EuclideanSpace ℂ (Grid k j)) :=
    (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp (LinearMap.pi
      fun i => T.comp ((LinearMap.proj i).comp X.subtype))
  have hW : Function.Injective W := by
    intro x y he
    apply Subtype.ext
    funext i
    apply hT
    exact congrArg (fun z : PiLp 2 (fun _ : Fin s => EuclideanSpace ℂ (Grid k j)) => z i) he
  let iso := LinearEquiv.ofInjective W hW
  let coord (i : Fin s) : LinearMap.range W →ₗ[ℂ] Polys k j :=
    ((LinearMap.proj i).comp X.subtype).comp iso.symm.toLinearMap
  let D := (k+j).choose k
  let g := (Fintype.equivFinOfCardEq (card_grid k j)).symm
  let ev (n : Fin D) : LinearMap.range W →ₗ[ℂ] EuclideanSpace ℂ (Fin s) :=
    (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp (LinearMap.pi fun i =>
      ((LinearMap.proj (g n)).comp (evaluation k j t)).comp (coord i))
  have hnorm (x : LinearMap.range W) : ‖x‖ ^ 2 = ∑ i, ‖T (coord i x)‖ ^ 2 := by
    change ‖x.val‖ ^ 2 = _
    have he : W (iso.symm x) = x.val := congrArg Subtype.val (iso.apply_symm_apply x)
    rw [← he, PiLp.norm_sq_eq_of_L2]
    rfl
  have hscale (x : LinearMap.range W) : μ ^ 2 * ‖x‖ ^ 2 ≤ ∑ n, ‖ev n x‖ ^ 2 := by
    rw [hnorm, Finset.mul_sum]
    calc
      _ ≤ ∑ i, ∑ β, ‖evaluation k j t (coord i x) β‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => hsc _
      _ = ∑ β, ∑ i, ‖evaluation k j t (coord i x) β‖ ^ 2 := Finset.sum_comm
      _ = ∑ n, ‖ev n x‖ ^ 2 := by
        rw [← g.sum_comp (fun β => ∑ i, ‖evaluation k j t (coord i x) β‖ ^ 2)]
        exact Finset.sum_congr rfl fun n _ => (PiLp.norm_sq_eq_of_L2 _ (ev n x)).symm
  have hD : 0 < D := Nat.choose_pos (by omega)
  have hy : D*h < Module.finrank ℂ (LinearMap.range W) := by
    rw [← iso.finrank_eq, Nat.mul_comm]; exact hdim
  obtain ⟨n, cols, S, hc, hm⟩ := sampled_coordinate_minor hD hy ev μ hμ hscale
  let P : Matrix (Fin s) (Fin (h+1)) (MvPolynomial (Fin k) ℂ) :=
    fun i a => (coord i (cols a)).val
  refine ⟨g n,P,S, fun i a => (coord i (cols a)).property, ?_, ?_, ?_⟩
  · apply Matrix.ext
    intro i a
    exact congrFun (show A.mulVec (fun i => P i a) = 0 from (iso.symm (cols a)).property) i
  · intro a
    simpa [hc a] using (hnorm (cols a)).symm
  · have hdet : MvPolynomial.eval (node t (g n)) (minor P S) =
        ((valueMatrix (fun a => ev n (cols a))).submatrix (rows S) id).det := by
      rw [minor, RingHom.map_det]
      rfl
    rwa [hdet]

/-- Spacing of the manuscript's simplex nodes. -/
def spacing (j : ℕ) : ℂ := (8 * ((j : ℂ) + 1))⁻¹

theorem spacing_ne_zero (j : ℕ) : spacing j ≠ 0 := by
  unfold spacing
  have h : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  exact inv_ne_zero (mul_ne_zero (by norm_num) h)

/-- Every node lies in the closed ball of radius 1/8, even in the stronger
coordinate sum norm. -/
theorem node_norm_sum_le {k j : ℕ} (β : Grid k j) :
    ∑ i, ‖node (spacing j) β i‖ ≤ (1/8 : ℝ) := by
  have hw : ‖spacing j‖ = (8 * ((j:ℝ)+1))⁻¹ := by
    have he : (j:ℂ)+1 = ((j+1:ℕ):ℂ) := by simp
    rw [spacing, norm_inv, norm_mul, he, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
    norm_num
  have hb : ∑ i, (((β.val i).val : ℕ) : ℝ) ≤ (j:ℝ) := by
    exact_mod_cast β.property
  calc
    _ = (8 * ((j:ℝ)+1))⁻¹ * ∑ i, ((β.val i).val : ℝ) := by
      simp [node, norm_mul, hw, Finset.mul_sum]
    _ ≤ (8 * ((j:ℝ)+1))⁻¹ * j :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ 1/8 := by
      rw [← div_eq_inv_mul]
      apply (div_le_iff₀ (by positivity)).mpr
      linarith

/-- For fixed complexity a single strictly positive bound works for every
input matrix. The columns are actual degree-bounded polynomial syzygies,
of joint factorial norm one, with a determinant evaluated at a simplex node. -/
theorem uniform_kernel_minor (k b s h m : ℕ) :
    let j := (k+1)*s^2*m
    ∃ η : ℝ, 0 < η ∧
      ∀ A : Matrix (Fin b) (Fin s) (MvPolynomial (Fin (k+1)) ℂ),
      (∀ i a, (A i a).totalDegree ≤ m) →
      (A.map (algebraMap _ (FractionRing (MvPolynomial (Fin (k+1)) ℂ)))).rank + (h+1) = s →
      ∃ (β : Grid (k+1) j) (P : Matrix (Fin s) (Fin (h+1)) (MvPolynomial (Fin (k+1)) ℂ))
        (S : RowSet s (h+1)) (hP : ∀ i a, P i a ∈ Polys (k+1) j),
        A * P = 0 ∧ (∀ a, (∑ i, factorialNormSq ⟨P i a, hP i a⟩) = 1) ∧
        η ≤ ‖MvPolynomial.eval (node (spacing j) β) (minor P S)‖ := by
  dsimp only
  let j := (k+1)*s^2*m
  by_cases hs : h+1 ≤ s
  · obtain ⟨μ,hμ,hsc⟩ := factorial_sampling_bound (k+1) j (spacing j) (spacing_ne_zero j)
    refine ⟨(μ / Real.sqrt ((k+1+j).choose (k+1))) ^ (h+1) / Real.sqrt (s.choose (h+1)), ?_, ?_⟩
    · have hD : 0 < (k+1+j).choose (k+1) := Nat.choose_pos (by omega)
      exact div_pos (pow_pos (div_pos hμ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hD))) _)
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos hs)))
    · intro A hA hr
      obtain ⟨β,P,S,hP,hker,hn,hm⟩ := transfer A weightedCoeff weightedCoeff_injective μ hμ
        (fun p => (norm_weightedCoeff_sq p).symm ▸ hsc p) (strict_kernel_dimension A hA hr)
      exact ⟨β,P,S,hP,hker, by simpa only [norm_weightedCoeff_sq] using hn,hm⟩
  · refine ⟨1, zero_lt_one, ?_⟩
    intro A hA hr
    omega

#print axioms uniform_kernel_minor
#print axioms node_norm_sum_le
end AD470.KernelMinor
