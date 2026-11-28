import AD470.WienerRing
import AD470.RationalKernelIdentity
import Mathlib.Data.Fintype.Perm

/-! Quantitative adjugate division in the actual ring of absolutely summable
coefficient arrays with addition-fiber convolution. -/

noncomputable section
namespace AD470.WienerMatrix
open WienerRing WienerNeumann WienerConvolution RationalKernelIdentity
open scoped BigOperators Matrix
open Matrix

variable {S : Type*} [AddCommMonoid S]

abbrev size (x : W S) : ℝ := normOne (coeff x)

omit [AddCommMonoid S] in
theorem size_nonneg (x : W S) : 0 ≤ size x := tsum_nonneg fun _ => norm_nonneg _

@[simp] theorem size_one : size (1 : W S) = 1 := by
  classical
  simp [size,coeff_one,normOne,delta,apply_ite norm]

omit [AddCommMonoid S] in
@[simp] theorem size_zero : size (0 : W S) = 0 := by
  simp [size,normOne]

omit [AddCommMonoid S] in
@[simp] theorem size_neg (x : W S) : size (-x) = size x := by simp [size,normOne]

omit [AddCommMonoid S] in
theorem size_add (x y : W S) : size (x+y) ≤ size x + size y := by
  simpa only [norm_eq_normOne] using norm_add_le (show L1 S from x) (show L1 S from y)

theorem size_sum {ι : Type*} (F : Finset ι) (f : ι → W S) :
    size (∑ i ∈ F, f i) ≤ ∑ i ∈ F, size (f i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i t h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h]
    exact (size_add ..).trans (add_le_add_left ih _)

theorem size_prod {ι : Type*} (F : Finset ι) (f : ι → W S) :
    size (∏ i ∈ F, f i) ≤ ∏ i ∈ F, size (f i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i t h ih =>
    rw [Finset.prod_insert h,Finset.prod_insert h]
    exact (normOne_mul ..).trans (mul_le_mul_of_nonneg_left ih (size_nonneg _))

theorem size_pow (x : W S) (n : ℕ) : size (x^n) ≤ size x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (normOne_mul ..).trans (mul_le_mul_of_nonneg_right ih (size_nonneg _))

/-- Each permutation contributes at most the product of the entry bounds. -/
theorem size_det {h : ℕ} (B : Matrix (Fin h) (Fin h) (W S)) (U : ℝ)
    (hB : ∀ i j, size (B i j) ≤ U) : size B.det ≤ h.factorial * U^h := by
  classical
  rw [Matrix.det_apply]
  refine (size_sum ..).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin h), U^h := by
      apply Finset.sum_le_sum
      intro π _
      have hp := (size_prod Finset.univ (fun i => B (π i) i)).trans
        (Finset.prod_le_prod (fun _ _ => size_nonneg _) (fun i _ => hB _ _))
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;>
        simpa [hs,Units.smul_def] using hp
    _ = _ := by simp [Fintype.card_perm]

/-- The cofactor estimate uses the determinant of the h by h deleted minor,
also when h=0 and the minor is empty. -/
theorem size_adjugate {h : ℕ} (B : Matrix (Fin (h+1)) (Fin (h+1)) (W S)) (U : ℝ)
    (hB : ∀ i j, size (B i j) ≤ U) (i j : Fin (h+1)) :
    size (B.adjugate i j) ≤ h.factorial * U^h := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  refine (normOne_mul ..).trans ?_
  have hsign := size_pow (-1 : W S) ((j:ℕ)+(i:ℕ))
  have hle : size ((-1 : W S)^((j:ℕ)+(i:ℕ))) ≤ 1 := by simpa using hsign
  exact (mul_le_of_le_one_left (size_nonneg _) hle).trans
    (size_det _ U (fun a b => hB _ _))

/-- Coordinate-row selector, usable in both the ordinary and mixed algebras. -/
def selector (R : Type*) [CommRing R] {s t : ℕ} (rows : Fin t ↪ Fin s) :
    Matrix (Fin t) (Fin s) R := fun i => Pi.single (rows i) 1

@[simp] theorem select_mul {R : Type*} [CommRing R] {s t n : ℕ} (rows : Fin t ↪ Fin s)
    (P : Matrix (Fin s) (Fin n) R) : selector R rows * P = P.submatrix rows id := by
  apply Matrix.ext
  intro i j
  change (Pi.single (rows i) 1) ⬝ᵥ (fun r => P r j) = P (rows i) j
  simp [single_dotProduct]

@[simp] theorem select_mulVec {R : Type*} [CommRing R] {s t : ℕ} (rows : Fin t ↪ Fin s)
    (H : Fin s → R) : (selector R rows).mulVec H = H ∘ rows := by
  funext i
  change (Pi.single (rows i) 1) ⬝ᵥ H = H (rows i)
  simp [single_dotProduct]

@[simp] theorem map_selector {R T : Type*} [CommRing R] [CommRing T] {s t : ℕ}
    (ψ : R →+* T) (rows : Fin t ↪ Fin s) : (selector R rows).map ψ = selector T rows := by
  classical
  apply Matrix.ext
  intro i j
  simp [selector,Matrix.map_apply,Pi.single_apply,apply_ite ψ]

/-- The coefficient choice is linear in H even when a row determinant has zeros
inside the longitudinal circle. -/
def coordinates {h s : ℕ} (P : Matrix (Fin s) (Fin (h+1)) (W S))
    (rows : Fin (h+1) ↪ Fin s) (u : W S) :
    (Fin s → W S) →ₗ[W S] (Fin (h+1) → W S) :=
  u • ((P.submatrix rows id).adjugate.mulVecLin.comp (selector (W S) rows).mulVecLin)

abbrev vectorSize {n : ℕ} (H : Fin n → W S) : ℝ := ∑ i, size (H i)

theorem coords_bound {h s : ℕ} (P : Matrix (Fin s) (Fin (h+1)) (W S))
    (rows : Fin (h+1) ↪ Fin s) (u : W S) (U K : ℝ) (hU : 0 ≤ U) (hK : 0 ≤ K)
    (hP : ∀ i j, size (P i j) ≤ U) (hu : size u ≤ K) (H : Fin s → W S) :
    vectorSize (coordinates P rows u H) ≤ (h+1) * K * (h.factorial * U^h) * vectorSize H := by
  classical
  let B := P.submatrix rows id
  let C := (h.factorial : ℝ) * U^h
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsub : ∑ j, size (H (rows j)) ≤ vectorSize H := by
    rw [← Finset.sum_map Finset.univ rows (fun i => size (H i))]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => size_nonneg _
  have hcell (i) : size (coordinates P rows u H i) ≤ K * (C * vectorSize H) := by
    change size (u * (B.adjugate *ᵥ ((selector (W S) rows) *ᵥ H)) i) ≤ _
    rw [select_mulVec]
    refine (normOne_mul ..).trans (mul_le_mul hu ?_ (size_nonneg _) hK)
    change size (∑ j, B.adjugate i j * H (rows j)) ≤ C * vectorSize H
    refine (size_sum ..).trans ?_
    calc
      _ ≤ ∑ j, C * size (H (rows j)) := Finset.sum_le_sum fun j _ =>
        (normOne_mul ..).trans (mul_le_mul_of_nonneg_right
          (size_adjugate B U (fun t a => hP _ _) i j) (size_nonneg _))
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsub hC
  exact (Finset.sum_le_sum (fun i _ => hcell i)).trans_eq (by simp [C]; ring)

/-- Apply the numerator identity in the ordinary (injective) realization and
reconstruct in the actual bilateral algebra. All bounds refer to the input
coefficient arrays in the latter algebra. -/
theorem reconstruct {R D : Type*} [CommRing R] [CommRing D] {s h : ℕ}
    (ι : R →+* D) (hι : Function.Injective ι) (ψ : R →+* W S)
    (P : Matrix (Fin s) (Fin (h+1)) R) (rows : Fin (h+1) ↪ Fin s) (H : Fin s → R)
    (hnum : ((defect P (selector R rows)).map ι).mulVec (ι ∘ H) = 0)
    (u : W S) (hu : u * ((P.map ψ).submatrix rows id).det = 1)
    (U K : ℝ) (hU : 0 ≤ U) (hK : 0 ≤ K) (hP : ∀ i j, size ((P.map ψ) i j) ≤ U)
    (hun : size u ≤ K) :
    let y := coordinates (P.map ψ) rows u (ψ ∘ H)
    (P.map ψ).mulVec y = ψ ∘ H ∧
      vectorSize y ≤ (h+1)*K*(h.factorial * U^h)*vectorSize (ψ ∘ H) := by
  refine ⟨?_,coords_bound _ rows u U K hU hK hP hun _⟩
  have he := reconstruct_in_target ι hι ψ P (selector R rows) H hnum u (by simpa using hu)
  simpa only [coordinates, LinearMap.smul_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply,
    map_selector, select_mul, select_mulVec] using he

/-- Reconstruction after the numerator identity has already been transported
to the bilateral algebra. The coordinates are obtained by one fixed linear map. -/
theorem reconstruct_in_wiener {s h : ℕ} (P : Matrix (Fin s) (Fin (h+1)) (W S))
    (rows : Fin (h+1) ↪ Fin s) (H : Fin s → W S)
    (hnum : (defect P (selector (W S) rows)).mulVec H = 0)
    (u : W S) (hu : u * (P.submatrix rows id).det = 1)
    (U K : ℝ) (hU : 0 ≤ U) (hK : 0 ≤ K) (hP : ∀ i j, size (P i j) ≤ U)
    (hun : size u ≤ K) :
    let y := coordinates P rows u H
    P.mulVec y = H ∧ vectorSize y ≤ (h+1)*K*(h.factorial * U^h)*vectorSize H := by
  simpa only [RingHom.id_apply, Matrix.map_id, Function.id_comp] using
    reconstruct (RingHom.id (W S)) Function.injective_id (RingHom.id (W S)) P rows H
      (by simpa using hnum) u (by simpa using hu) U K hU hK hP hun

#print axioms size_adjugate
#print axioms coords_bound
#print axioms reconstruct
#print axioms reconstruct_in_wiener
end AD470.WienerMatrix
