import AD470.LocalKernel
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The zero-variable base of the uniform local kernel theorem. -/

noncomputable section
open scoped BigOperators Matrix
namespace AD470.LocalKernel

open WienerRing WienerConvolution PowerSeriesWiener

/-- The sole Taylor coefficient in zero variables is a ring homomorphism. -/
def baseValue : Taylor 0 →+* ℂ :=
  (MvPowerSeries.constantCoeff (Fin 0) ℂ).comp (toFormal (Fin 0))

@[simp] theorem baseValue_coeff (f : Taylor 0) : baseValue f = WienerRing.coeff f 0 := rfl

theorem baseValue_injective : Function.Injective baseValue := by
  intro f g h
  apply WienerRing.ext
  intro a
  rw [Subsingleton.elim a 0]
  exact h

@[simp] theorem baseSize (f : Taylor 0) : normOne (WienerRing.coeff f) = ‖baseValue f‖ := by
  apply tsum_eq_single 0
  intro a ha
  exact (ha (Subsingleton.elim _ _)).elim

/-- Taylor evaluation at the unique point agrees with the sole coefficient. -/
theorem zero_variable_evaluation (f : Taylor 0) (z : Fin 0 → ℂ) :
    (∑' a, WienerRing.coeff f a * ChartSubstitution.monomialValue z a) = baseValue f := by
  rw [tsum_eq_single (0 : Fin 0 →₀ ℕ) (fun a h => (h (Subsingleton.elim a 0)).elim)]
  simp [ChartSubstitution.monomialValue]

@[simp] theorem zero_variable_restriction (r : Radius) (f : Taylor 0) :
    restriction r f = f := by
  apply baseValue_injective
  simp

abbrev basePolynomial := MvPolynomial.isEmptyRingEquiv ℂ (Fin 0)

@[simp] theorem baseValue_polynomial (p : Poly 0) :
    baseValue (ofPolynomial (Fin 0) p) = basePolynomial p := by
  rw [MvPolynomial.isEmptyRingEquiv_eq_coeff_zero]
  rfl

@[simp] theorem baseValue_scalar (z : ℂ) : baseValue (algebraMap ℂ (Taylor 0) z) = z := by
  change baseValue (ofPolynomial _ (MvPolynomial.C z)) = z
  rw [baseValue_polynomial]
  exact basePolynomial.apply_symm_apply z

def baseLinear : Taylor 0 →ₗ[ℂ] ℂ where
  toFun := baseValue
  map_add' := map_add _
  map_smul' := fun z f => coeff_smul z f 0

private theorem euclidean_le_l1 {s : ℕ} (x : EuclideanSpace ℂ (Fin s)) :
    ‖x‖ ≤ ∑ i, ‖x i‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))).mp
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)

/-- In zero variables the orthonormal basis of the scalar kernel has at most
s columns. Its coefficient operator and every polynomial column have summed
coefficient norm bounded with the same matrix-independent constant s. -/
theorem zero_variable_frame {b s : ℕ} (A : Matrix (Fin b) (Fin s) (Poly 0)) :
    HasFrame A 0 s (s : ℝ) unitRadius := by
  classical
  let B := A.map basePolynomial
  let U := WithLp.linearEquiv 2 ℂ (Fin s → ℂ)
  let S := LinearMap.ker (B.mulVecLin.comp U.toLinearMap)
  let n := Module.finrank ℂ S
  have hn : n ≤ s := by simpa only [finrank_euclideanSpace_fin] using S.finrank_le
  let e := stdOrthonormalBasis ℂ S
  let P : Matrix (Fin s) (Fin n) (Poly 0) :=
    Matrix.of (fun i j => MvPolynomial.C ((e j).val i))
  have hC (z : ℂ) : basePolynomial (MvPolynomial.C z) = z :=
    basePolynomial.apply_symm_apply z
  have hAP : A * P = 0 := by
    funext i j
    apply basePolynomial.injective
    have h := congrFun (show B.mulVec (U (e j).val) = 0 from (e j).property) i
    change basePolynomial ((A * P) i j) = basePolynomial 0
    simpa only [Matrix.mul_apply, P, Matrix.of_apply, map_sum, map_mul, hC, map_zero,
      B, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] using h
  let V₀ := U.symm.toLinearMap.comp
    ((LinearMap.pi (fun i : Fin s => baseLinear.comp (LinearMap.proj i))).comp
    (Inputs A).subtype)
  have hV₀ (H : Inputs A) : V₀ H ∈ S := by
    change B.mulVec (U (V₀ H)) = 0
    funext i
    have h := congrFun (show (A.map (ofPolynomial (Fin 0))).mulVec H.val = 0 from H.property) i
    have hh := congrArg baseValue h
    rw [RingHom.map_mulVec] at hh
    simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply,
      baseValue_polynomial, Pi.zero_apply, map_zero] using hh
  let V : Inputs A →ₗ[ℂ] S := V₀.codRestrict S hV₀
  let E := WithLp.linearEquiv 2 ℂ (Fin n → ℂ)
  let coords := E.toLinearMap.comp (e.repr.toLinearEquiv.toLinearMap.comp V)
  let T : Inputs A →ₗ[ℂ] (Fin n → Taylor 0) := LinearMap.pi
    (fun j => (Algebra.linearMap ℂ (Taylor 0)).comp ((LinearMap.proj j).comp coords))
  refine ⟨n, hn, P, hAP, ?_, ?_, T, ?_⟩
  · intro i j
    simp [P]
  · intro j
    have hj : ∀ i, ‖(e j).val i‖ ≤ 1 := fun i =>
      (PiLp.norm_apply_le (e j).val i).trans_eq (e.norm_eq_one j)
    simpa [P, polynomialColumnSize] using
      (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hj i))
  · intro H
    have hv (i : Fin s) : (V H).val i = baseValue (H.val i) := rfl
    have ht (j : Fin n) : baseValue (T H j) = e.repr (V H) j :=
      baseValue_scalar _
    constructor
    · have hV : ‖V H‖ ≤ vectorSize H.val := by
        simpa only [vectorSize, baseSize, hv] using euclidean_le_l1 (V H).val
      have hvnon : 0 ≤ vectorSize H.val := (norm_nonneg _).trans hV
      calc
        vectorSize (T H) = ∑ j : Fin n, ‖e.repr (V H) j‖ := by
          unfold vectorSize
          apply Finset.sum_congr rfl
          intro j _
          rw [baseSize, ht]
        _ ≤ ∑ _ : Fin n, vectorSize H.val := Finset.sum_le_sum (fun j _ =>
            (PiLp.norm_apply_le (e.repr (V H)) j).trans ((e.repr.norm_map _).le.trans hV))
        _ = (n : ℝ) * vectorSize H.val := by simp
        _ ≤ (s : ℝ) * vectorSize H.val := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hvnon
    · funext i
      apply baseValue_injective
      let q : S →ₗ[ℂ] ℂ := (LinearMap.proj i).comp (U.toLinearMap.comp S.subtype)
      have h := congrArg q (e.sum_repr (V H))
      rw [map_sum] at h
      simp only [map_smul, smul_eq_mul] at h
      change (∑ j, e.repr (V H) j * (e j).val i) = (V H).val i at h
      rw [RingHom.map_mulVec]
      simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply,
        RingHom.comp_apply, P, Matrix.of_apply, show ∀ x, restrictHom 0 unitRadius x = x from
        restriction_one, baseValue_polynomial, hC, ht, restriction_one, hv, mul_comm] using h

theorem uniform_zero_variables (m b s : ℕ) : UniformClaim 0 m b s := by
  exact ⟨0, s, s, Nat.cast_nonneg _, unitRadius, fun A _ => zero_variable_frame A⟩

end AD470.LocalKernel
