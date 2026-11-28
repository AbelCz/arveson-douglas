import AD470.CoreWeak

/-! The physical product homotopy identity, including its correction term on
compact smooth forms which need not be closed. -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace AD470.CompactHomotopy
open SchwartzMatching SchwartzKernel GaussianKernelBounds ExteriorHomotopy WeakDolbeault FormRows
variable {d s r : ℕ}

def compactCore (f : Space d → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : Core d where
  toFun := f
  smooth' := hf
  decay' m n := by
    have hcont : Continuous (fun x => ‖x‖^m * ‖iteratedFDeriv ℝ n f x‖) :=
      (continuous_norm.pow _).mul (hf.continuous_iteratedFDeriv (by exact_mod_cast (le_top : (n : ENat) ≤ ⊤))).norm
    have hcomp : HasCompactSupport (fun x => ‖x‖^m * ‖iteratedFDeriv ℝ n f x‖) :=
      ((hc.iteratedFDeriv (𝕜 := ℝ) n).comp_left (g := fun T => ‖T‖) (norm_zero)).mul_left
    obtain ⟨B,hB⟩ := hcont.bounded_above_of_compact_support hcomp
    exact ⟨B,fun x => (Real.le_norm_self _).trans (hB x)⟩

def weightedCore (f : Space d → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : Core d :=
  compactCore (fun x => DensityTransport.U x * f x) (DensityTransport.U_smooth.mul hf) hc.mul_left

def pack (u : Fin s → Form (Core d) r) : Form (Space d → Fin s → ℂ) r := fun t x a => u a t x

theorem kernel_pack (K : Kind) (j : Fin d) (v : Fin s → Core d) (x : Space d) (a : Fin s) :
    ProductKernel.operator K j (fun y i => v i y) x a = coordinateCLM K j (v a) x := by
  let F (w : ℂ) : Fin s → ℂ := K.kernel (x j) w • (fun i => v i (Function.update x j w))
  let B := ∑ i, SchwartzMap.seminorm ℂ 0 0 (v i)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => apply_nonneg ..)
  have hb (y : Space d) : ‖fun i => v i y‖ ≤ B := by
    apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro i
    exact ((v i).norm_le_seminorm ℂ y).trans (Finset.single_le_sum (f := fun i => SchwartzMap.seminorm ℂ 0 0 (v i)) (fun i _ => apply_nonneg _ _) (Finset.mem_univ i))
  have hF : Measurable F := by
    exact (K.measurable_kernel.comp (measurable_const.prodMk measurable_id)).smul
      (measurable_pi_lambda _ fun i => (v i).continuous.measurable.comp (contDiff_update 1 x j (𝕜 := ℝ)).continuous.measurable)
  have hi : Integrable F area := by
    apply ((CauchyCore.row_mass K (x j)).1.mul_const B).mono' hF.aestronglyMeasurable
    filter_upwards with w
    change ‖K.kernel (x j) w • (fun i => v i (Function.update x j w))‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  rw [coordinateCLM_apply]
  exact ((ContinuousLinearMap.proj a : (Fin s → ℂ) →L[ℂ] ℂ).integral_comp_comm hi).symm

theorem homotopy_pack (axes : Fin r → Fin d) (u : Fin s → Form (Core d) r) :
    MovingHomotopyBound.homotopy r axes (pack u) =
      pack (fun a => ExteriorHomotopy.homotopy r (fun i => C (axes i)) (fun i => P (axes i)) (u a)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext t x a
    cases hb : t 0
    · simp only [MovingHomotopyBound.homotopy,ExteriorHomotopy.homotopy,pair,hb,Bool.false_eq_true,
        if_false,Pi.add_apply,MovingHomotopyBound.componentOp,pack,lift,SchwartzMap.add_apply]
      congr 1
      · exact kernel_pack .. 
      · have he := ih (Fin.tail axes) (fun i => part false (u i))
        change ProductKernel.operator .bargmann (axes 0)
          (MovingHomotopyBound.homotopy r (Fin.tail axes) (pack (fun i => part false (u i))) (Fin.tail t)) x a = _
        rw [he]
        exact kernel_pack ..
    · simp only [MovingHomotopyBound.homotopy,ExteriorHomotopy.homotopy,pair,hb,if_true,pack]
      rfl

theorem physical_homotopy (u : Fin s → Form (Core d) d) :
    MovingSolver.productHomotopy (CoreWeak.physical u) =
      CoreWeak.physical (fun a => ExteriorHomotopy.homotopy d C P (u a)) := by
  have he : MovingSolver.weight (CoreWeak.physical u) = pack u := by
    funext t x a
    change DensityTransport.U x * (u a t x / DensityTransport.U x) = _
    field_simp [pack,DensityTransport.U_ne]
  rw [MovingSolver.productHomotopy,he,homotopy_pack]
  funext t x a
  change (DensityTransport.U x)⁻¹ * _ = _ / DensityTransport.U x
  simp only [pack,id_eq,div_eq_mul_inv,mul_comm]

theorem core_identity (u : Fin s → Form (Core d) d) (h : ∀ a, u a (fun _ => false) = 0) :
    WeakD (MovingSolver.productHomotopy (CoreWeak.physical u)) (CoreWeak.physical u -
      MovingSolver.productHomotopy (CoreWeak.physical (fun a => differential d D (u a)))) := by
  rw [physical_homotopy,physical_homotopy]
  have he : CoreWeak.physical (fun a => u a - ExteriorHomotopy.homotopy d C P (differential d D (u a))) =
      CoreWeak.physical u - CoreWeak.physical (fun a => ExteriorHomotopy.homotopy d C P (differential d D (u a))) := by
    funext t x a
    exact sub_div .. 
  rw [← he]
  exact CoreWeak.weakHomotopyIdentity u h


theorem classical_physical (u : Fin s → Form (Core d) d) (t : Fin d → Bool) (a : Fin s) (x : Space d) :
    (∑ j, dbarCoord j (fun y => row d t (CoreWeak.physical u) j y a) x) =
      CoreWeak.physical (fun i => differential d D (u i)) t x a := by
  let e : (Space d → Fin s → ℂ) →+ (Space d → ℂ) :=
    { toFun := fun v y => v y a, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let q : Core d →+ (Space d → ℂ) :=
    { toFun := fun v y => v y / DensityTransport.U y, map_zero' := by funext; simp, map_add' := fun v w => by funext; simp [add_div] }
  have he (j) : dbarCoord j (fun y => row d t (CoreWeak.physical u) j y a) x =
      D j (row d t (u a) j) x / DensityTransport.U x := by
    rw [show (fun y => row d t (CoreWeak.physical u) j y a) = q (row d t (u a) j) from
      (row_map e d t (CoreWeak.physical u) j).symm.trans (row_map q d t (u a) j),
      eq_div_iff (DensityTransport.U_ne _),mul_comm]
    exact DensityTransport.intertwine_schwartz j x _
  simp_rw [he]
  change _ = differential d D (u a) t x / DensityTransport.U x
  rw [differential_eq_row,← Finset.sum_div]
  congr 1
  simpa only [SchwartzMap.delta_apply] using
    (map_sum (SchwartzMap.delta ℂ ℂ x) (fun j => D j (row d t (u a) j)) Finset.univ).symm

/-- The actual physical homotopy on a compact smooth field whose scalar
component vanishes. The input may have a nonzero exterior derivative g. -/
theorem compact_identity (f g : Form (Space d → Fin s → ℂ) d)
    (hf : ∀ t a, ContDiff ℝ ∞ (fun x => f t x a))
    (hc : ∀ t a, HasCompactSupport (fun x => f t x a))
    (hz : f (fun _ => false) = 0)
    (hg : ∀ t a x, (∑ j, dbarCoord j (fun y => row d t f j y a) x) = g t x a) :
    WeakD (MovingSolver.productHomotopy f) (f - MovingSolver.productHomotopy g) := by
  let u (a : Fin s) (t : Fin d → Bool) := weightedCore _ (hf t a) (hc t a)
  have hu : CoreWeak.physical u = f := by
    funext t x a
    change DensityTransport.U x * f t x a / DensityTransport.U x = _
    field_simp [DensityTransport.U_ne]
  have hzero (a) : u a (fun _ => false) = 0 := by
    ext x
    change DensityTransport.U x * f (fun _ => false) x a = 0
    rw [hz]
    exact mul_zero _
  have hdiff : CoreWeak.physical (fun i => differential d D (u i)) = g := by
    funext t x a
    rw [← classical_physical,hu,hg]
  simpa only [hu,hdiff] using core_identity u hzero

end AD470.CompactHomotopy
