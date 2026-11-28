import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Matrix.Mul

noncomputable section
namespace Problem470.Transverse
open Polynomial
open scoped BigOperators
variable {R : Type*} [CommRing R] {b s j m : ℕ}

/-- Decode the j longitudinal coefficients of each source column. -/
def decode (h : Fin s × Fin j → R) (c : Fin s) : R[X] :=
  ∑ l : Fin j, X^(l : ℕ) * C (h (c,l))

def entry (p : R[X]) (t l : ℕ) := if l ≤ t then p.coeff (t-l) else 0

/-- The largest included output index is j+m-1. -/
def flatten (A : Matrix (Fin b) (Fin s) R[X]) (j m : ℕ) :
    Matrix (Fin b × Fin (j+m)) (Fin s × Fin j) R :=
  fun ri cl => entry (A ri.1 cl.1) ri.2 cl.2

private theorem product_coeff (A : Matrix (Fin b) (Fin s) R[X])
    (h : Fin s × Fin j → R) (r : Fin b) (t : ℕ) :
    (A.mulVec (decode h) r).coeff t =
      ∑ c, ∑ l : Fin j, entry (A r c) t l * h (c,l) := by
  simp only [Matrix.mulVec, dotProduct, decode, Finset.mul_sum, ← mul_assoc,
    finset_sum_coeff, coeff_mul_C, coeff_mul_X_pow', entry]

theorem exact_flattening (A : Matrix (Fin b) (Fin s) R[X])
    (hA : ∀ r c t, m < t → (A r c).coeff t = 0) (h : Fin s × Fin j → R) :
    A.mulVec (decode h) = 0 ↔ (flatten A j m).mulVec h = 0 := by
  have rows (r : Fin b) (t : Fin (j+m)) :
      (A.mulVec (decode h) r).coeff t = (flatten A j m).mulVec h (r,t) := by
    rw [product_coeff]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, flatten]
  constructor
  · intro eqn
    funext rt
    rw [← rows rt.1 rt.2, eqn]
    simp
  · intro eqn
    funext r
    apply Polynomial.ext
    intro t
    change (A.mulVec (decode h) r).coeff t = (0 : R[X]).coeff t
    by_cases ht : t < j+m
    · rw [rows r ⟨t,ht⟩, eqn]
      simp
    · rw [product_coeff, coeff_zero]
      apply Finset.sum_eq_zero
      intro c _
      apply Finset.sum_eq_zero
      intro l _
      have hl := l.isLt
      simp [entry, hA r c (t-l) (by omega)]

/-- The same coefficient system works over polynomial and analytic
    coefficient rings and after evaluation at every transverse point. -/
theorem flatten_base_change {S : Type*} [CommRing S] (φ : R →+* S)
    (A : Matrix (Fin b) (Fin s) R[X]) :
    flatten (fun r c => (A r c).map φ) j m =
      (flatten A j m).map φ := by
  funext rt cl
  simp only [flatten, entry, Matrix.map_apply, Polynomial.coeff_map]
  split <;> simp_all

#print axioms exact_flattening
#print axioms flatten_base_change
end Problem470.Transverse
