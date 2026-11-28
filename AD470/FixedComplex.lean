import AD470.GraphDivision
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Polynomial.Basic

noncomputable section
open scoped BigOperators Matrix
namespace AD470.FixedComplex
open LocalKernel PowerSeriesWiener
open SimplexSampling (Polys)

variable {k b s : ℕ}

theorem finite_generating_row (I : Ideal (Poly k)) :
    ∃ s m : ℕ, ∃ A : Fin s → Poly k, Ideal.span (Set.range A) = I ∧ ∀ i, (A i).totalDegree ≤ m := by
  obtain ⟨s,A,hgen⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    ((isNoetherianRing_iff_ideal_fg _).mp inferInstance I)
  refine ⟨s,Finset.univ.sup (fun i => (A i).totalDegree),A,hgen,?_⟩
  exact fun i => Finset.le_sup (f := fun i => (A i).totalDegree) (Finset.mem_univ i)

/-- Differential between fixed coordinate spaces, with its polynomial entries. -/
structure Differential (k : ℕ) where
  target : ℕ
  source : ℕ
  degree : ℕ
  matrix : Matrix (Fin target) (Fin source) (Poly k)
  bounded : ∀ i a, (matrix i a).totalDegree ≤ degree

abbrev idealSpace (I : Ideal (Poly k)) (L : ℕ) : Submodule ℂ (Polys k L) :=
  (I.restrictScalars ℂ).comap (Polys k L).subtype

local instance (I : Ideal (Poly k)) (L : ℕ) : Module.Free ℂ (idealSpace I L) :=
  Module.Free.of_divisionRing ℂ (idealSpace I L)

abbrev first (I : Ideal (Poly k)) (L : ℕ) : Differential k where
  target := 1
  source := Module.finrank ℂ (idealSpace I L)
  degree := L
  matrix _ a := (((Module.finBasis ℂ (idealSpace I L)) a).val).val
  bounded _ a := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp
    (((Module.finBasis ℂ (idealSpace I L)) a).val).property

theorem first_mem (I : Ideal (Poly k)) (L : ℕ) (a) : (first I L).matrix 0 a ∈ I :=
  ((Module.finBasis ℂ (idealSpace I L)) a).property

theorem first_represents (I : Ideal (Poly k)) (L : ℕ) (p : Poly k)
    (hp : p ∈ I) (hd : p.totalDegree ≤ L) :
    ∃ u : Fin (first I L).source → ℂ, ∑ a, u a • (first I L).matrix 0 a = p := by
  let f : idealSpace I L := ⟨⟨p,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hd⟩,hp⟩
  let e := Module.finBasis ℂ (idealSpace I L)
  let inc := (Polys k L).subtype.comp (idealSpace I L).subtype
  refine ⟨e.repr f,?_⟩
  have he := congrArg inc (e.sum_repr f)
  simpa only [map_sum,map_smul] using he

abbrev kernelSpace (P : Differential k) (L : ℕ) := AdjugateFrame.boundedKernel P.matrix L

local instance (P : Differential k) (L : ℕ) : Module.Free ℂ (kernelSpace P L) :=
  Module.Free.of_divisionRing ℂ (kernelSpace P L)

abbrev nextAt (P : Differential k) (L : ℕ) : Differential k where
  target := P.source
  source := Module.finrank ℂ (kernelSpace P L)
  degree := L
  matrix i a := (((Module.finBasis ℂ (kernelSpace P L)) a).val i).val
  bounded i a := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp
    (((Module.finBasis ℂ (kernelSpace P L)) a).val i).property

theorem consecutive_zero (P : Differential k) (L : ℕ) :
    P.matrix * (nextAt P L).matrix = 0 := by
  apply Matrix.ext
  intro i a
  have h := ((Module.finBasis ℂ (kernelSpace P L)) a).property
  change P.matrix.mulVec (fun r => (nextAt P L).matrix r a) = 0 at h
  exact congrFun h i

/-- Any column of the given cutoff in the polynomial kernel lies in the
fixed coefficient space, including columns selected after affine changes. -/
theorem next_represents (P : Differential k) (L : ℕ) (p : Fin P.source → Poly k)
    (hp : P.matrix.mulVec p = 0) (hd : ∀ i, (p i).totalDegree ≤ L) :
    ∃ u : Fin (nextAt P L).source → ℂ,
      ∀ i, ∑ a, u a • (nextAt P L).matrix i a = p i := by
  let f : kernelSpace P L := ⟨fun i => ⟨p i,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (hd i)⟩,hp⟩
  let e := Module.finBasis ℂ (kernelSpace P L)
  refine ⟨e.repr f,?_⟩
  intro i
  let inc := (Polys k L).subtype.comp ((LinearMap.proj i).comp (kernelSpace P L).subtype)
  have he := congrArg inc (e.sum_repr f)
  simpa only [map_sum,map_smul] using he

/-- The local cutoff depends only on the already fixed preceding differential. -/
def nextDegree (P : Differential k) : ℕ :=
  Classical.choose (uniform_polynomial_kernel k P.degree P.target P.source)

theorem cutoff_works (P : Differential k) :
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ r : Radius,
      ∀ B : Matrix (Fin P.target) (Fin P.source) (Poly k),
        (∀ i a, (B i a).totalDegree ≤ P.degree) → HasFrame B (nextDegree P) N C r :=
  Classical.choose_spec (uniform_polynomial_kernel k P.degree P.target P.source)

abbrev sequence (I : Ideal (Poly k)) (L₁ : ℕ) : ℕ → Differential k
  | 0 => first I L₁
  | n+1 =>
    let P := sequence I L₁ n
    nextAt P (nextDegree P)

/-- Restrict this single sequence to the d+1 differentials in the proof. -/
theorem complex_identity (I : Ideal (Poly k)) (L₁ n : ℕ) :
    (sequence I L₁ n).matrix * (sequence I L₁ (n+1)).matrix = 0 :=
  consecutive_zero _ _

/-- Polynomial vector represented by a fixed vector of coefficient coordinates. -/
def combination (P : Differential k) :
    (Fin P.source → ℂ) →ₗ[ℂ] (Fin P.target → Poly k) where
  toFun x i := ∑ a, x a • P.matrix i a
  map_add' x y := by funext i; simp [add_smul, Finset.sum_add_distrib]
  map_smul' z x := by funext i; simp [Finset.smul_sum,smul_smul]

theorem combination_first_injective (I : Ideal (Poly k)) (L : ℕ) :
    Function.Injective (combination (first I L)) := by
  let e := Module.finBasis ℂ (idealSpace I L)
  let inc := (Polys k L).subtype.comp (idealSpace I L).subtype
  have hval x : inc (e.equivFun.symm x) = combination (first I L) x 0 := by
    rw [e.equivFun_symm_apply,map_sum]
    simp only [map_smul]
    rfl
  intro x y h
  apply e.equivFun.symm.injective
  apply Subtype.ext
  apply Subtype.ext
  exact (hval x).trans ((congrFun h 0).trans (hval y).symm)

theorem combination_next_injective (P : Differential k) (L : ℕ) :
    Function.Injective (combination (nextAt P L)) := by
  let e := Module.finBasis ℂ (kernelSpace P L)
  intro x y h
  apply e.equivFun.symm.injective
  apply Subtype.ext
  funext i
  apply Subtype.ext
  let inc := (Polys k L).subtype.comp ((LinearMap.proj i).comp (kernelSpace P L).subtype)
  have hval w : inc (e.equivFun.symm w) = combination (nextAt P L) w i := by
    rw [e.equivFun_symm_apply,map_sum]
    simp only [map_smul]
    rfl
  exact (hval x).trans ((congrFun h i).trans (hval y).symm)

end AD470.FixedComplex
