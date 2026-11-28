import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.Data.Complex.Basic

/-! Rank-drop cancellation takes place in ordinary polynomials and formal power
series. No no-zero-divisors property of the bilateral Wiener algebra is used. -/

noncomputable section
open Matrix
open scoped BigOperators Matrix
namespace AD470.RationalKernelIdentity

variable {s b h : ℕ} {R : Type*} [CommRing R]

/-- J can be any row map, including the coordinate projection chosen for the pivot. -/
def defect (P : Matrix (Fin s) (Fin h) R) (J : Matrix (Fin h) (Fin s) R) :
    Matrix (Fin s) (Fin s) R :=
  (J*P).det • (1 : Matrix (Fin s) (Fin s) R) - P * (J*P).adjugate * J

theorem defect_mul_frame (P : Matrix (Fin s) (Fin h) R) (J : Matrix (Fin h) (Fin s) R) :
    defect P J * P = 0 := by
  rw [defect, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_assoc (P * _) J P, Matrix.mul_assoc P, Matrix.adjugate_mul,
    Matrix.mul_smul, Matrix.mul_one, sub_self]

/-- A nonzero selected minor and the nullity count force the frame to span
    the entire rational kernel, without any statement about special fibers. -/
theorem span_from_minor {K : Type*} [Field K] (A : Matrix (Fin b) (Fin s) K)
    (P : Matrix (Fin s) (Fin h) K) (J : Matrix (Fin h) (Fin s) K)
    (hAP : A * P = 0) (hdet : (J*P).det ≠ 0) (hrank : A.rank + h = s) :
    ∀ x, A.mulVec x = 0 → ∃ u, P.mulVec u = x := by
  have hpivot : Function.Injective (J*P).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit)
  have hinj : Function.Injective P.mulVecLin := by
    intro x y he
    apply hpivot
    simpa only [← Matrix.mulVec_mulVec] using congrArg J.mulVec he
  have incl : LinearMap.range P.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    rintro _ ⟨u,rfl⟩
    change A.mulVec (P.mulVec u) = 0
    rw [Matrix.mulVec_mulVec, hAP, Matrix.zero_mulVec]
  have hdim : Module.finrank K (LinearMap.range P.mulVecLin) = h := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]
  have hnull := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hnull
  change Module.finrank K (LinearMap.range A.mulVecLin) + h = s at hrank
  have heq := Submodule.eq_of_le_of_finrank_le incl (by omega)
  intro x hx
  change x ∈ LinearMap.range P.mulVecLin
  rw [heq]
  exact hx

/-- A matrix whose rows vanish on ker A is a left matrix multiple of A over a field. -/
theorem rational_row_factor {K : Type*} [Field K] (A : Matrix (Fin b) (Fin s) K)
    (D : Matrix (Fin s) (Fin s) K)
    (hker : ∀ x, A.mulVec x = 0 → D.mulVec x = 0) :
    ∃ V : Matrix (Fin s) (Fin b) K, D = V*A := by
  let a := Matrix.toLin' A
  let d := Matrix.toLin' D
  have row (i : Fin s) :
      ∃ q : (Fin b → K) →ₗ[K] K, a.dualMap q = (LinearMap.proj i).comp d := by
    change (LinearMap.proj i).comp d ∈ LinearMap.range a.dualMap
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro x hx
    exact congrFun (hker x hx) i
  choose q hq using row
  have eqn : (LinearMap.pi q).comp a = d := by
    apply LinearMap.ext
    intro x
    funext i
    exact LinearMap.congr_fun (hq i) x
  refine ⟨LinearMap.toMatrix' (LinearMap.pi q), ?_⟩
  simpa only [a, d, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin'] using
    (congrArg LinearMap.toMatrix' eqn).symm

private theorem map_smul {T : Type*} [CommRing T] (φ : R →+* T) (r : R)
    (M : Matrix (Fin b) (Fin s) R) : (r • M).map φ = φ r • M.map φ := by
  ext i j
  exact map_mul φ r (M i j)

/-- One nonzero scalar clears all entries of a rational row factor simultaneously. -/
theorem clear_row_factor [IsDomain R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (A : Matrix (Fin b) (Fin s) R) (D : Matrix (Fin s) (Fin s) R)
    (W : Matrix (Fin s) (Fin b) K)
    (hW : D.map (algebraMap R K) = W * A.map (algebraMap R K)) :
    ∃ r : R, r ≠ 0 ∧ ∃ V : Matrix (Fin s) (Fin b) R, r • D = V*A := by
  let φ := algebraMap R K
  obtain ⟨r,hr⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
    (fun t : Fin s × Fin b => W t.1 t.2)
  choose w hw using hr
  let V : Matrix (Fin s) (Fin b) R := fun i j => w (i,j)
  have hmap : V.map φ = φ r • W := by
    ext i j
    exact (hw (i,j)).trans (Algebra.smul_def (r : R) (W i j))
  have heq : ((r : R) • D).map φ = (V*A).map φ := by
    rw [map_smul, Matrix.map_mul, hmap, Matrix.smul_mul, hW]
  refine ⟨r,nonZeroDivisors.coe_ne_zero r,V,?_⟩
  ext i j
  exact IsFractionRing.injective R K (congrArg (fun M : Matrix (Fin s) (Fin s) K => M i j) heq)

/-- Fraction-field spanning of ker A suffices for the polynomial certificate r D = V A.
    No rank hypothesis on any particular specialization of A appears. -/
theorem cleared_defect [IsDomain R] (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (A : Matrix (Fin b) (Fin s) R) (P : Matrix (Fin s) (Fin h) R)
    (J : Matrix (Fin h) (Fin s) R)
    (hspan : ∀ x, (A.map (algebraMap R K)).mulVec x = 0 →
      ∃ u, (P.map (algebraMap R K)).mulVec u = x) :
    ∃ r : R, r ≠ 0 ∧ ∃ V : Matrix (Fin s) (Fin b) R, r • defect P J = V*A := by
  let φ := algebraMap R K
  have hDP : (defect P J).map φ * P.map φ = 0 := by
    rw [← Matrix.map_mul, defect_mul_frame, Matrix.map_zero _ (map_zero φ)]
  have hkernel (x) (hx : (A.map φ).mulVec x = 0) : ((defect P J).map φ).mulVec x = 0 := by
    obtain ⟨u, rfl⟩ := hspan x hx
    rw [Matrix.mulVec_mulVec, hDP, Matrix.zero_mulVec]
  obtain ⟨W,hW⟩ := rational_row_factor (A.map φ) ((defect P J).map φ) hkernel
  exact clear_row_factor A (defect P J) W hW

/-- Map a cleared polynomial identity into a domain and cancel the denominator there.
    H may be an arbitrary kernel section in the target ring. -/
theorem cancel_in_domain {T : Type*} [CommRing T] [NoZeroDivisors T] (φ : R →+* T)
    (hinj : Function.Injective φ) (A : Matrix (Fin b) (Fin s) R)
    (D : Matrix (Fin s) (Fin s) R)
    (cert : ∃ r : R, r ≠ 0 ∧ ∃ V : Matrix (Fin s) (Fin b) R, r • D = V*A)
    (H : Fin s → T) (hH : (A.map φ).mulVec H = 0) : (D.map φ).mulVec H = 0 := by
  obtain ⟨r,hr,V,he⟩ := cert
  have hφ : φ r ≠ 0 := fun hz => hr (hinj (hz.trans (map_zero φ).symm))
  have heq : φ r • D.map φ = V.map φ * A.map φ := by
    rw [← map_smul, he, Matrix.map_mul]
  have hzero : φ r • (D.map φ).mulVec H = 0 := by
    rw [← Matrix.smul_mulVec_assoc, heq, ← Matrix.mulVec_mulVec, hH, Matrix.mulVec_zero]
  funext i
  exact (mul_eq_zero.mp (congrFun hzero i)).resolve_left hφ

abbrev Poly (k : ℕ) := MvPolynomial (Fin k) ℂ
abbrev Series (k : ℕ) := MvPowerSeries (Fin k) ℂ

/-- First change polynomial coordinates by an automorphism, then embed in
    ordinary (unilateral in every variable) formal power series. -/
def chartToSeries {k : ℕ} (e : Poly k ≃+* Poly k) : Poly k →+* Series k :=
  MvPolynomial.coeToMvPowerSeries.ringHom.comp e.toRingHom

theorem chartToSeries_injective {k : ℕ} (e : Poly k ≃+* Poly k) :
    Function.Injective (chartToSeries e) :=
  (MvPolynomial.coe_injective (Fin k) ℂ).comp e.injective

/-- The actual ordinary power-series kernel identity after an invertible polynomial chart. -/
theorem formal_series_defect {k : ℕ} (A : Matrix (Fin b) (Fin s) (Poly k))
    (P : Matrix (Fin s) (Fin h) (Poly k)) (J : Matrix (Fin h) (Fin s) (Poly k))
    (hspan : ∀ x, (A.map (algebraMap _ (FractionRing (Poly k)))).mulVec x = 0 →
      ∃ u, (P.map (algebraMap _ (FractionRing (Poly k)))).mulVec u = x)
    (e : Poly k ≃+* Poly k) (H : Fin s → Series k)
    (hH : (A.map (chartToSeries e)).mulVec H = 0) :
    ((defect P J).map (chartToSeries e)).mulVec H = 0 :=
  cancel_in_domain _ (chartToSeries_injective e) A (defect P J)
    (cleared_defect (FractionRing (Poly k)) A P J hspan) H hH

/-- Explicit affine substitution in each variable, including arbitrary centers and
    a separate nonzero dilation for each longitudinal and transverse coordinate. -/
def affineSub {k : ℕ} (c t : Fin k → ℂ) : Poly k →ₐ[ℂ] Poly k :=
  MvPolynomial.aeval fun i => MvPolynomial.C (c i) + MvPolynomial.C (t i) * MvPolynomial.X i

theorem affineSub_injective {k : ℕ} (c t : Fin k → ℂ) (ht : ∀ i, t i ≠ 0) :
    Function.Injective (affineSub c t) := by
  let g : Poly k →ₐ[ℂ] Poly k := MvPolynomial.aeval fun i =>
    MvPolynomial.C ((t i)⁻¹) * (MvPolynomial.X i - MvPolynomial.C (c i))
  have hinv : g.comp (affineSub c t) = AlgHom.id ℂ (Poly k) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, affineSub, MvPolynomial.aeval_X, AlgHom.id_apply]
    have gc (z : ℂ) : g (MvPolynomial.C z) = MvPolynomial.C z := g.commutes z
    rw [map_add, map_mul, gc, gc]
    simp only [g, MvPolynomial.aeval_X]
    rw [← mul_assoc, ← map_mul (MvPolynomial.C : ℂ →+* Poly k), mul_inv_cancel₀ (ht i),
      map_one, one_mul]
    abel
  apply Function.LeftInverse.injective (g := g)
  intro x
  exact DFunLike.congr_fun hinv x

/-- Ordinary-series cancellation with all frame and chart hypotheses reduced to
    an actual polynomial syzygy, pivot nonvanishing, rational rank, and a nonsingular
    diagonal affine substitution after any initial invertible polynomial chart. -/
theorem affine_series_identity {k : ℕ} (A : Matrix (Fin b) (Fin s) (Poly k))
    (P : Matrix (Fin s) (Fin h) (Poly k)) (J : Matrix (Fin h) (Fin s) (Poly k))
    (hAP : A*P = 0) (hpivot : (J*P).det ≠ 0)
    (hrank : (A.map (algebraMap _ (FractionRing (Poly k)))).rank + h = s)
    (e : Poly k ≃+* Poly k) (c t : Fin k → ℂ) (ht : ∀ i, t i ≠ 0)
    (H : Fin s → Series k) :
    let φ : Poly k →+* Series k := MvPolynomial.coeToMvPowerSeries.ringHom.comp
      ((affineSub c t).toRingHom.comp e.toRingHom)
    (A.map φ).mulVec H = 0 → ((defect P J).map φ).mulVec H = 0 := by
  intro φ hH
  let F := FractionRing (Poly k)
  let f := algebraMap (Poly k) F
  have hmap : A.map f * P.map f = 0 := by
    rw [← Matrix.map_mul, hAP, Matrix.map_zero _ (map_zero f)]
  have hpiv : (J.map f * P.map f).det ≠ 0 := by
    rw [← Matrix.map_mul]
    change (f.mapMatrix (J*P)).det ≠ 0
    rw [← RingHom.map_det]
    intro hz
    exact hpivot (IsFractionRing.injective (Poly k) F (hz.trans (map_zero f).symm))
  have hspan := span_from_minor (A.map f) (P.map f) (J.map f) hmap hpiv hrank
  have hφ : Function.Injective φ := (MvPolynomial.coe_injective (Fin k) ℂ).comp
    ((affineSub_injective c t ht).comp e.injective)
  exact cancel_in_domain φ hφ A (defect P J) (cleared_defect F A P J hspan) H hH

/-- Ring maps transport the determinant/adjugate formula itself. -/
theorem map_defect {T : Type*} [CommRing T] (φ : R →+* T) (P : Matrix (Fin s) (Fin h) R)
    (J : Matrix (Fin h) (Fin s) R) :
    (defect P J).map φ = defect (P.map φ) (J.map φ) := by
  have hdet : φ (J*P).det = (J.map φ * P.map φ).det := by
    rw [φ.map_det, RingHom.mapMatrix_apply, Matrix.map_mul]
  have hadj : (J*P).adjugate.map φ = (J.map φ * P.map φ).adjugate := by
    simpa only [RingHom.mapMatrix_apply, Matrix.map_mul] using φ.map_adjugate (J*P)
  simp only [defect, Matrix.map_sub _ (map_sub φ), map_smul,
    Matrix.map_one _ (map_zero φ) (map_one φ), Matrix.map_mul, hdet, hadj]

/-- After proving the numerator identity in an injective ordinary ambient ring, it
    can be used in *any* commutative target ring. Only a certified inverse u of the
    determinant is multiplied in that target ring; arbitrary elements are never canceled. -/
theorem reconstruct_in_target {D T : Type*} [CommRing D] [CommRing T]
    (ι : R →+* D) (hι : Function.Injective ι) (ψ : R →+* T)
    (P : Matrix (Fin s) (Fin h) R) (J : Matrix (Fin h) (Fin s) R) (H : Fin s → R)
    (hnum : ((defect P J).map ι).mulVec (ι ∘ H) = 0) (u : T)
    (hu : u * (J.map ψ * P.map ψ).det = 1) :
    (P.map ψ).mulVec (u • (J.map ψ * P.map ψ).adjugate.mulVec ((J.map ψ).mulVec (ψ ∘ H))) =
      ψ ∘ H := by
  have hraw : (defect P J).mulVec H = 0 := by
    funext i
    apply hι
    rw [ι.map_mulVec, hnum]
    exact (map_zero ι).symm
  have hm : ((defect P J).map ψ).mulVec (ψ ∘ H) = 0 := by
    funext i
    rw [← ψ.map_mulVec, hraw]
    exact map_zero ψ
  rw [map_defect, defect, Matrix.sub_mulVec, sub_eq_zero, Matrix.smul_mulVec_assoc,
    Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hm
  rw [Matrix.mulVec_smul, ← hm, smul_smul, hu, one_smul]

end AD470.RationalKernelIdentity
