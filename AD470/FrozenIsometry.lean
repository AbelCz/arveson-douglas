import AD470.FrozenTransport

/-! Square Euclidean coordinates for one fixed level and center. -/

noncomputable section
open scoped BigOperators
namespace AD470.FrozenIsometry

open FrozenTransport FixedComplex
variable {k : ℕ}

/-- The Euclidean coefficient realization of the level has trivial kernel. -/
theorem coordinates_injective (I : Ideal (Poly k)) (L : ℕ) (a : Fin k → ℂ) (n : ℕ) :
    Function.Injective (coordinates I L a n).euclidean := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  apply (movingSq_eq_zero_iff I L a n v).mp
  rw [movingSq_euclidean,hv,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]

private def rangeBasis (I : Ideal (Poly k)) (L : ℕ) (a : Fin k → ℂ) (n : ℕ) :
    OrthonormalBasis (Fin (sequence I L n).source) ℂ (LinearMap.range (coordinates I L a n).euclidean) :=
  (stdOrthonormalBasis ℂ _).reindex (finCongr
    ((LinearMap.finrank_range_of_inj (coordinates_injective I L a n)).trans (Module.finrank_fin_fun ℂ)))

/-- V is onto Euclidean space of the same complex dimension as the fixed
coefficient space. Its inverse is therefore defined on every ball-frame column. -/
def change (I : Ideal (Poly k)) (L : ℕ) (a : Fin k → ℂ) (n : ℕ) :
    (Fin (sequence I L n).source → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (sequence I L n).source) :=
  (LinearEquiv.ofInjective _ (coordinates_injective I L a n)).trans
    (rangeBasis I L a n).repr.toLinearEquiv

theorem change_sq (I : Ideal (Poly k)) (L : ℕ) (a : Fin k → ℂ) (n : ℕ)
    (v : Fin (sequence I L n).source → ℂ) :
    ‖change I L a n v‖^2 = movingSq I L a n v := by
  rw [movingSq_euclidean]
  change ‖(rangeBasis I L a n).repr ((LinearEquiv.ofInjective _ (coordinates_injective I L a n)) v)‖^2 = _
  rw [LinearIsometryEquiv.norm_map, Submodule.coe_norm, LinearEquiv.ofInjective_apply]

theorem change_symm_sq (I : Ideal (Poly k)) (L : ℕ) (a : Fin k → ℂ) (n : ℕ)
    (x : EuclideanSpace ℂ (Fin (sequence I L n).source)) :
    movingSq I L a n ((change I L a n).symm x) = ‖x‖^2 := by
  rw [← change_sq, LinearEquiv.apply_symm_apply]

theorem change_norm (I : Ideal (Poly k)) (L : ℕ) (a : Fin k → ℂ) (n : ℕ)
    (v : Fin (sequence I L n).source → ℂ) :
    ‖change I L a n v‖ = Real.sqrt (movingSq I L a n v) := by
  rw [← change_sq, Real.sqrt_sq (norm_nonneg _)]

theorem change_symm_norm (I : Ideal (Poly k)) (L : ℕ) (a : Fin k → ℂ) (n : ℕ)
    (x : EuclideanSpace ℂ (Fin (sequence I L n).source)) :
    Real.sqrt (movingSq I L a n ((change I L a n).symm x)) = ‖x‖ := by
  rw [change_symm_sq,Real.sqrt_sq (norm_nonneg _)]

/-- The identical square coordinate change on ordinary coordinate tuples,
for multiplication of the differential matrix by the inverse. -/
def tupleChange (I : Ideal (Poly k)) (L : ℕ) (a : Fin k → ℂ) (n : ℕ) :
    (Fin (sequence I L n).source → ℂ) ≃ₗ[ℂ] (Fin (sequence I L n).source → ℂ) :=
  (change I L a n).trans (WithLp.linearEquiv 2 ℂ _)

theorem tupleChange_sq (I : Ideal (Poly k)) (L : ℕ) (a : Fin k → ℂ) (n : ℕ)
    (v : Fin (sequence I L n).source → ℂ) :
    (∑ i, ‖tupleChange I L a n v i‖^2) = movingSq I L a n v := by
  rw [← change_sq,PiLp.norm_sq_eq_of_L2]
  rfl

theorem tupleChange_symm_sq (I : Ideal (Poly k)) (L : ℕ) (a : Fin k → ℂ) (n : ℕ)
    (x : Fin (sequence I L n).source → ℂ) :
    movingSq I L a n ((tupleChange I L a n).symm x) = ∑ i, ‖x i‖^2 := by
  rw [← tupleChange_sq,LinearEquiv.apply_symm_apply]

end AD470.FrozenIsometry
