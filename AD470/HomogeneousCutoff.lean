import AD470.HomogeneousMovingLift
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Homogeneity is used on the original ideal to choose a homogeneous
basis of its degree cutoff. This includes all nilpotent quotient structures. -/
noncomputable section
namespace AD470.HomogeneousCutoff
open MvPolynomial FixedComplex SimplexSampling
variable {d : ℕ}

abbrev inclusion (I : Ideal (Poly d)) (D : ℕ) : idealSpace I D →ₗ[ℂ] Poly d :=
  (Polys d D).subtype.comp (idealSpace I D).subtype

theorem basis_exists (I : Ideal (Poly d)) (D : ℕ)
    (hI : ∀ f ∈ I, ∀ n, homogeneousComponent n f ∈ I) :
    ∃ (s : ℕ) (p : Fin s → Poly d) (k : Fin s → ℕ), homogeneousCutoffBasis I D p k := by
  classical
  let S : Set (idealSpace I D) := {v | ∃ n, (inclusion I D v).IsHomogeneous n}
  have hinj : Function.Injective (inclusion I D) :=
    (Polys d D).injective_subtype.comp (idealSpace I D).injective_subtype
  have hs : ⊤ ≤ Submodule.span ℂ S := by
    intro v _
    let f := inclusion I D v
    have hd : f.totalDegree ≤ D := (mem_restrictTotalDegree _ _ _).mp v.val.property
    have hc (n) : (homogeneousComponent n f).totalDegree ≤ D := by
      by_cases hn : n ≤ D
      · exact (homogeneousComponent_isHomogeneous n f).totalDegree_le.trans hn
      · rw [homogeneousComponent_eq_zero n f (lt_of_le_of_lt hd (by omega : D < n))]
        simp
    let w (n : ℕ) : idealSpace I D :=
      ⟨⟨homogeneousComponent n f,(mem_restrictTotalDegree _ _ _).mpr (hc n)⟩,hI f v.property n⟩
    have hw : (∑ n ∈ Finset.range (f.totalDegree+1), w n) = v := by
      apply hinj
      rw [map_sum]
      exact sum_homogeneousComponent f
    rw [← hw]
    exact Submodule.sum_mem _ fun n _ => Submodule.subset_span
      (show w n ∈ S from ⟨n,homogeneousComponent_isHomogeneous n f⟩)
  let b := Basis.ofSpan (K := ℂ) (s := S) hs
  let e := (Module.Finite.finite_basis b).equivFin
  let c := b.reindex e
  have hc (i) : c i ∈ S := Basis.ofSpan_subset (K := ℂ) (s := S) hs ⟨e.symm i,(Basis.reindex_apply ..).symm⟩
  choose k hk using hc
  have hker : LinearMap.ker (inclusion I D) = ⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    exact hinj ((LinearMap.mem_ker.mp hv).trans (map_zero _).symm)
  refine ⟨_,fun i => inclusion I D (c i),k,c.linearIndependent.map' _ hker,hk,?_⟩
  intro f
  have he : Submodule.span ℂ (Set.range (fun i => inclusion I D (c i))) = LinearMap.range (inclusion I D) := by
    change Submodule.span ℂ (Set.range (inclusion I D ∘ c)) = _
    rw [Set.range_comp,← Submodule.map_span,c.span_eq,Submodule.map_top]
  rw [he]
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨v.property,(mem_restrictTotalDegree _ _ _).mp v.val.property⟩
  · rintro ⟨hi,hd⟩
    exact ⟨⟨⟨f,(mem_restrictTotalDegree _ _ _).mpr hd⟩,hi⟩,rfl⟩

end AD470.HomogeneousCutoff
