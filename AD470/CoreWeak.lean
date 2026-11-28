import AD470.SchwartzMatching
import AD470.MovingSolver

/-! The weak equation on physical fields obtained by removing the Gaussian
half-density from a Schwartz form. The right hand side retains the full
derivative, so the result can be applied to nonclosed approximations. -/
noncomputable section
namespace AD470.CoreWeak
open ExteriorHomotopy SchwartzMatching WeakDolbeault FormRows
variable {d s : ℕ}

def physicalMap : (Fin s → Core d) →+ (Space d → Fin s → ℂ) where
  toFun v x a := v a x / DensityTransport.U x
  map_zero' := by ext; simp
  map_add' v w := by ext; simp [add_div]

def physical (u : Fin s → Form (Core d) d) :
    Form (Space d → Fin s → ℂ) d := fun t => physicalMap (fun a => u a t)

theorem weakDifferential (u : Fin s → Form (Core d) d) :
    WeakD (physical u) (physical (fun a => differential d D (u a))) := by
  apply weakD_of_classical
  · intro b i
    change ContDiff ℝ _ (fun x => u i b x / DensityTransport.U x)
    simp only [div_eq_mul_inv]
    exact ((u i b).smooth _).mul (DensityTransport.U_smooth.inv DensityTransport.U_ne)
  intro t i x
  let eval : (Space d → Fin s → ℂ) →+ (Space d → ℂ) :=
    { toFun := fun v y => v y i, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let un : Core d →+ (Space d → ℂ) :=
    { toFun := fun v y => v y / DensityTransport.U y
      map_zero' := by funext; simp
      map_add' := fun v w => by funext; simp [add_div] }
  have hr (j) : (fun y => row d t (physical u) j y i) =
      (fun y => row d t (u i) j y / DensityTransport.U y) := by
    exact (row_map eval d t (physical u) j).symm.trans (row_map un d t (u i) j)
  have he (j) : dbarCoord j (fun y => row d t (physical u) j y i) x =
      D j (row d t (u i) j) x / DensityTransport.U x := by
    rw [hr, eq_div_iff (DensityTransport.U_ne _), mul_comm]
    exact DensityTransport.intertwine_schwartz j x _
  simp_rw [he]
  change _ = differential d D (u i) t x / DensityTransport.U x
  rw [differential_eq_row,← Finset.sum_div]
  congr 1
  simpa only [SchwartzMap.delta_apply] using
    (map_sum (SchwartzMap.delta ℂ ℂ x) (fun j => D j (row d t (u i) j)) Finset.univ).symm

theorem weakHomotopyIdentity (u : Fin s → Form (Core d) d)
    (h : ∀ a, u a (fun _ => false) = 0) :
    WeakD (physical (fun a => homotopy d C P (u a)))
      (physical (fun a => u a - homotopy d C P (differential d D (u a)))) := by
  have hd (a) : differential d D (homotopy d C P (u a)) =
      u a - homotopy d C P (differential d D (u a)) := by
    have he := form_identity (u a)
    rw [projection_annihilates P _ (h a), sub_zero] at he
    exact eq_sub_of_add_eq he
  simpa only [hd] using weakDifferential (fun a => homotopy d C P (u a))

end AD470.CoreWeak
