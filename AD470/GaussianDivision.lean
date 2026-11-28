import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! Coefficient formulation of the degree-uniform Gaussian estimate.
The outer polynomial variables are the auxiliary variables w, and the inner ones are z.
The estimate is defined here as a target proposition, without postulating it. -/

noncomputable section
namespace AD470

open MvPolynomial
open scoped BigOperators

abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℂ
abbrev Joint (d : ℕ) := MvPolynomial (Fin d) (Poly d)

def factorialWeight {d : ℕ} (a : Fin d →₀ ℕ) : ℝ :=
  ∏ i, ((a i).factorial : ℝ)

/-- Squared polynomial Fock norm in the normalized Gaussian coefficient metric. -/
def fockSq {d : ℕ} (p : Poly d) : ℝ :=
  ∑ a ∈ p.support, factorialWeight a * Complex.normSq (p.coeff a)

/-- Independent copies of the same coefficient metric in the z and w variables. -/
def jointSq {d : ℕ} (g : Joint d) : ℝ :=
  ∑ a ∈ g.support, factorialWeight a * fockSq (g.coeff a)

/-- Substitute z_i + w_i for each coordinate. -/
def shifted {d : ℕ} : Poly d →+* Joint d :=
  eval₂Hom (C.comp C) (fun i => C (X i) + X i)

def jet {d s : ℕ} (p c : Fin s → Poly d) : Joint d :=
  ∑ l, shifted (p l) * C (c l)

def homogeneousCutoffBasis {d s : ℕ} (I : Ideal (Poly d)) (D : ℕ)
    (p : Fin s → Poly d) (degrees : Fin s → ℕ) : Prop :=
  LinearIndependent ℂ p ∧
    (∀ l, (p l).IsHomogeneous (degrees l)) ∧
    ∀ f : Poly d, f ∈ Submodule.span ℂ (Set.range p) ↔ f ∈ I ∧ f.totalDegree ≤ D

/-- Includes the convention that negative homogeneous grades contain only zero. -/
def correctCoefficientGrade {d : ℕ} (n k : ℕ) (c : Poly d) : Prop :=
  c = 0 ∨ (k ≤ n ∧ c.IsHomogeneous (n-k))

def gaussianDivision (d : ℕ) (I : Ideal (Poly d)) : Prop :=
  ∃ (D : ℕ) (K : ℝ), 0 ≤ K ∧
    (∃ (s : ℕ) (p : Fin s → Poly d) (degrees : Fin s → ℕ),
      homogeneousCutoffBasis I D p degrees) ∧
    ∀ (s : ℕ) (p : Fin s → Poly d) (degrees : Fin s → ℕ),
      homogeneousCutoffBasis I D p degrees →
      ∀ (n : ℕ) (F : Poly d), F ∈ I → F.IsHomogeneous n →
        ∃ c : Fin s → Poly d,
          (∀ l, correctCoefficientGrade n (degrees l) (c l)) ∧
          (∑ l, p l * c l) = F ∧ jointSq (jet p c) ≤ K * fockSq F

/-- Full linchpin, stated without presupposing that a uniform estimate exists. -/
def degreeUniformDivisionTarget : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ I : Ideal (Poly d), I ≠ ⊤ →
    (∀ (f : Poly d), f ∈ I → ∀ n, homogeneousComponent n f ∈ I) →
    gaussianDivision d I

theorem factorialWeight_nonneg {d : ℕ} (a : Fin d →₀ ℕ) : 0 ≤ factorialWeight a :=
  Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _

theorem fockSq_nonneg {d : ℕ} (p : Poly d) : 0 ≤ fockSq p :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (factorialWeight_nonneg _) (Complex.normSq_nonneg _)

@[simp] theorem fockSq_zero (d : ℕ) : fockSq (0 : Poly d) = 0 := by
  simp [fockSq]

/-- Extract a single outer Taylor coefficient, with its exact factorial weight. -/
theorem weighted_coeff_le_jointSq {d : ℕ} (g : Joint d) (a : Fin d →₀ ℕ) :
    factorialWeight a * fockSq (g.coeff a) ≤ jointSq g := by
  classical
  by_cases ha : a ∈ g.support
  · exact Finset.single_le_sum
      (fun b _ => mul_nonneg (factorialWeight_nonneg b) (fockSq_nonneg _)) ha
  · have hz : g.coeff a = 0 := not_mem_support_iff.mp ha
    rw [hz, fockSq_zero, mul_zero]
    exact Finset.sum_nonneg fun b _ => mul_nonneg (factorialWeight_nonneg b) (fockSq_nonneg _)

theorem vacuum_shifted {d : ℕ} (p : Poly d) : constantCoeff (shifted p) = p := by
  have h : (constantCoeff : Joint d →+* Poly d).comp shifted = RingHom.id (Poly d) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [shifted]
    · intro i
      simp [shifted]
  exact DFunLike.congr_fun h p

theorem vacuum_jet {d s : ℕ} (p c : Fin s → Poly d) :
    constantCoeff (jet p c) = ∑ l, p l * c l := by
  simp [jet, vacuum_shifted]

theorem first_shifted {d : ℕ} (i : Fin d) (p : Poly d) :
    (shifted p).coeff (Finsupp.single i 1) = pderiv i p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hne : (0 : Fin d →₀ ℕ) ≠ Finsupp.single i 1 := by
      intro h
      simpa using congrArg (fun m : Fin d →₀ ℕ => m i) h
    simp [shifted, coeff_C, pderiv_C, hne]
  | add p q hp hq => simp [coeff_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, show shifted (X j : Poly d) = C (X j) + X j by simp [shifted],
        mul_add, coeff_add, mul_comm (shifted p) (C (X j)), coeff_C_mul, hp,
        coeff_mul_X', pderiv_mul]
    by_cases hij : j = i
    · subst j
      simp [← constantCoeff_eq, vacuum_shifted, mul_comm]
    · simp [hij, Finsupp.support_single_ne_zero, mul_comm]

theorem first_jet {d s : ℕ} (i : Fin d) (p c : Fin s → Poly d) :
    (jet p c).coeff (Finsupp.single i 1) = ∑ l, pderiv i (p l) * c l := by
  classical
  rw [jet, coeff_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_comm, coeff_C_mul, first_shifted, mul_comm]

theorem unitWeight {d : ℕ} (i : Fin d) : factorialWeight (Finsupp.single i 1) = 1 := by
  classical
  apply Finset.prod_eq_one
  intro j _
  by_cases h : i = j
  · subst j
    simp
  · simp [Finsupp.single_apply, h]

theorem first_jet_le {d s : ℕ} (i : Fin d) (p c : Fin s → Poly d) :
    fockSq (∑ l, pderiv i (p l) * c l) ≤ jointSq (jet p c) := by
  simpa [unitWeight, first_jet] using weighted_coeff_le_jointSq (jet p c) (Finsupp.single i 1)

theorem derivative_mod_ideal {d s : ℕ} (i : Fin d) (I : Ideal (Poly d))
    (p c : Fin s → Poly d) (hp : ∀ l, p l ∈ I) :
    pderiv i (∑ l, p l * c l) - (jet p c).coeff (Finsupp.single i 1) ∈ I := by
  rw [map_sum, first_jet]
  simp only [pderiv_mul, Finset.sum_add_distrib, add_sub_cancel_left]
  exact I.sum_mem fun l _ => I.mul_mem_right _ (hp l)

#print axioms first_jet_le
#print axioms derivative_mod_ideal
end AD470
