import AD470.MixedSlices
import AD470.Prior.TransverseSyzygy

/-! The concrete polynomial system for the next induction dimension. The
rows are (equation row, longitudinal output degree), and the columns are
(source coordinate, retained longitudinal degree). -/

noncomputable section
open scoped BigOperators Matrix Polynomial
namespace AD470.FlattenedSystem
open MixedSlices LaurentSplit PowerSeriesWiener WienerRing WienerMatrix

abbrev Poly (k : ℕ) := MvPolynomial (Fin k) ℂ
abbrev Taylor (k : ℕ) := W (Fin k →₀ ℕ)

variable {k m j b s h : ℕ}

/-- First express each entry of A as a univariate polynomial over transverse polynomials. -/
def longitudinal (A : Matrix (Fin b) (Fin s) (Poly (k+1))) :
    Matrix (Fin b) (Fin s) (Polynomial (Poly k)) :=
  fun r c => MvPolynomial.finSuccEquiv ℂ k (A r c)

/-- The actual b(j+m) by sj polynomial block matrix. -/
def block (j m : ℕ) (A : Matrix (Fin b) (Fin s) (Poly (k+1))) :
    Matrix (Fin (b*(j+m))) (Fin (s*j)) (Poly k) :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (Problem470.Transverse.flatten (longitudinal A) j m)

theorem block_degree (A : Matrix (Fin b) (Fin s) (Poly (k+1)))
    (hA : ∀ r c, (A r c).totalDegree ≤ m) (r : Fin (b*(j+m))) (c : Fin (s*j)) :
    ((block j m A) r c).totalDegree ≤ m := by
  let rt : Fin b × Fin (j+m) := finProdFinEquiv.symm r
  let cl : Fin s × Fin j := finProdFinEquiv.symm c
  change (Problem470.Transverse.entry (longitudinal A rt.1 cl.1) rt.2.val cl.2.val).totalDegree ≤ m
  unfold Problem470.Transverse.entry
  split
  · exact (slice_polynomial_degree (A rt.1 cl.1) _).trans (hA _ _)
  · simp

def packInput (q : Fin j → Fin s → Transverse k) (i : Fin (s*j)) : Taylor k :=
  let ct : Fin s × Fin j := finProdFinEquiv.symm i
  toTaylor k (q ct.2 ct.1)

theorem packInput_size (q : Fin j → Fin s → Transverse k) :
    vectorSize (packInput q) = ∑ c, ∑ t, size (q t c) := by
  let F (ct : Fin s × Fin j) := size (toTaylor k (q ct.2 ct.1))
  calc
    vectorSize (packInput q) = ∑ ct, F ct := finProdFinEquiv.symm.sum_comp F
    _ = _ := by simp only [F, Fintype.sum_prod_type, toTaylor_norm]

private theorem symbol_coeff {R : Type*} [CommRing R] (M : MatrixCoeffs R m b s)
    (r : Fin b) (c : Fin s) (n : ℕ) :
    (symbol M r c).coeff n = if hn : n < m+1 then M ⟨n,hn⟩ r c else 0 := by
  classical
  simp only [symbol, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
  by_cases hn : n < m+1
  · rw [dif_pos hn, Finset.sum_eq_single (⟨n,hn⟩ : Fin (m+1))]
    · simp
    · intro l _ hne
      have hval : l.val ≠ n := fun he => hne (Fin.ext he)
      simp [hval]
    · simp
  · have hval (l : Fin (m+1)) : l.val ≠ n := by have hl := l.isLt; omega
    simp [hn, hval]

private theorem symbol_entry (A : Matrix (Fin b) (Fin s) (Poly (k+1)))
    (hA : ∀ r c, (A r c).totalDegree ≤ m) (r : Fin b) (c : Fin s) (n : ℕ) :
    toTaylor k ((symbol (matrixSlices m (A.map mixedPoly)) r c).coeff n) =
      ofPolynomial _ ((longitudinal A r c).coeff n) := by
  rw [symbol_coeff]
  by_cases hn : n < m+1
  · rw [dif_pos hn]
    exact slice_polynomial _ n
  · have hd : (longitudinal A r c).natDegree ≤ m := by
      rw [longitudinal, MvPolynomial.natDegree_finSuccEquiv]
      exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans (hA _ _)
    rw [dif_neg hn, map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]

private theorem same_blocks (A : Matrix (Fin b) (Fin s) (Poly (k+1)))
    (hA : ∀ r c, (A r c).totalDegree ≤ m) :
    (Problem470.Transverse.flatten (symbol (matrixSlices m (A.map mixedPoly))) j m).map
      (toTaylor k) = (Problem470.Transverse.flatten (longitudinal A) j m).map (ofPolynomial _) := by
  funext rt cl
  simp only [Matrix.map_apply, Problem470.Transverse.flatten, Problem470.Transverse.entry]
  split
  · exact symbol_entry A hA _ _ _
  · simp

/-- Every solution of all longitudinal coefficient equations is an actual
    lower-dimensional Taylor kernel section of the polynomial block matrix. -/
theorem kernel_of_equations (A : Matrix (Fin b) (Fin s) (Poly (k+1)))
    (hA : ∀ r c, (A r c).totalDegree ≤ m) (q : Fin j → Fin s → Transverse k)
    (hq : Equations (matrixSlices m (A.map mixedPoly)) q) :
    ((block j m A).map (ofPolynomial _)).mulVec (packInput q) = 0 := by
  let M := matrixSlices m (A.map mixedPoly)
  let B := symbol M
  let qq (ct : Fin s × Fin j) := q ct.2 ct.1
  have deg (r : Fin b) (c : Fin s) (n : ℕ) (hn : m < n) : (B r c).coeff n = 0 := by
    rw [show (B r c).coeff n = _ from symbol_coeff M r c n, dif_neg (by omega)]
  have hk : B.mulVec (LaurentSplit.decode q) = 0 := (polynomial_kernel_iff_equations M q).mpr hq
  have same : Problem470.Transverse.decode qq = LaurentSplit.decode q := by
    funext c
    simp only [Problem470.Transverse.decode, LaurentSplit.decode, qq, Polynomial.X_pow_mul_C,
      Polynomial.C_mul_X_pow_eq_monomial]
  have hflat : (Problem470.Transverse.flatten B j m).mulVec qq = 0 :=
    (Problem470.Transverse.exact_flattening B deg qq).mp (same.symm ▸ hk)
  have mapped : ((Problem470.Transverse.flatten B j m).map (toTaylor k)).mulVec
      (toTaylor k ∘ qq) = 0 := by
    funext i
    rw [← (toTaylor k).map_mulVec, hflat]
    exact map_zero _
  have orig : ((Problem470.Transverse.flatten (longitudinal A) j m).map (ofPolynomial _)).mulVec
      (toTaylor k ∘ qq) = 0 := by
    rw [← same_blocks A hA]
    exact mapped
  funext i
  let rt : Fin b × Fin (j+m) := finProdFinEquiv.symm i
  let F (ct : Fin s × Fin j) :=
    ofPolynomial _ (Problem470.Transverse.flatten (longitudinal A) j m rt ct) * toTaylor k (qq ct)
  calc
    ((block j m A).map (ofPolynomial _)).mulVec (packInput q) i = ∑ ct, F ct :=
      finProdFinEquiv.symm.sum_comp F
    _ = 0 := congrFun orig rt

/-- Apply the block-matrix construction to the true mixed remainder. The
    input norm is exactly the mass of that remainder and obeys the matrix
    product estimate before the next induction step. -/
theorem residual_system (A : Matrix (Fin b) (Fin s) (Poly (k+1)))
    (P : Matrix (Fin s) (Fin h) (Poly (k+1))) (v : Fin h → Mixed k) (H : Fin s → Mixed k)
    (hA : ∀ r c, (A r c).totalDegree ≤ m) (hP : ∀ r c, (P r c).totalDegree ≤ j)
    (hAP : A*P=0) (hPv : (P.map mixedPoly).mulVec v=H)
    (hH : ∀ n, n<0 → ∀ c a, coeff (H c) (n,a)=0) :
    let Q := residual (P.map mixedPoly) v
    let q := truncate j (vectorSlices Q)
    let w := packInput q
    (∀ r c, ((block j m A) r c).totalDegree ≤ m) ∧
    ((block j m A).map (ofPolynomial _)).mulVec w = 0 ∧
    vectorSize w = vectorSize Q ∧
    vectorSize w ≤ ∑ r, ∑ c, size (mixedPoly (P r c)) * size (v c) := by
  let φ := (toMixed k).comp (ofPolynomial (Fin (k+1)))
  have hzero : A.map mixedPoly * P.map mixedPoly = 0 := by
    change A.map φ * P.map φ = 0
    rw [← Matrix.map_mul, hAP, Matrix.map_zero _ (map_zero φ)]
  obtain ⟨_, _, _, hcoeff, hmass, hbound⟩ :=
    residual_descent (A.map mixedPoly) (P.map mixedPoly) v H
      (fun r c => polynomial_window _ (hA r c)) (fun r c => polynomial_window _ (hP r c))
      hzero hPv hH
  exact ⟨block_degree A hA, kernel_of_equations A hA _ hcoeff,
    (packInput_size _).trans hmass, (packInput_size _).le.trans hbound⟩

end AD470.FlattenedSystem
