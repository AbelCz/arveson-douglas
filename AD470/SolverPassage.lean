import AD470.SolverEnergy

/-! Local convergence of the full correction term in the smooth homotopy
formula, and finiteness of physical compact smooth fields. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace AD470.SolverPassage
open MovingSolver FormClosure GraphCore SolverEnergy

theorem local_sub {d s : ℕ} {f g : FormClosure.Fields d s} (hf : Local f) (hg : Local g) :
    Local (f-g) := fun t a => (hf t a).sub (hg t a)

theorem converges_sub {d s : ℕ} {f g : ℕ → FormClosure.Fields d s} {a b : FormClosure.Fields d s}
    (hf : ∀ m, Local (f m)) (hg : ∀ m, Local (g m)) (ha : Local a) (hb : Local b)
    (hfa : Converges f a) (hgb : Converges g b) : Converges (fun m => f m - g m) (a-b) := by
  intro t i K hK
  let F := fun m x => f m t x i - a t x i
  let G := fun m x => g m t x i - b t x i
  let μ := (ProductKernel.flat d).restrict K
  have hF (m) : Integrable (F m) μ := ((hf m t i).sub (ha t i)).integrableOn_isCompact hK
  have hG (m) : Integrable (G m) μ := ((hg m t i).sub (hb t i)).integrableOn_isCompact hK
  have he (m x) : (f m - g m) t x i - (a-b) t x i = F m x - G m x := by
    dsimp [F,G]; abel
  simp_rw [he]
  apply squeeze_zero (fun m => integral_nonneg fun _ => norm_nonneg _)
    (g := fun m => (∫ x, ‖F m x‖ ∂μ) + ∫ x, ‖G m x‖ ∂μ)
  · intro m
    rw [← integral_add (hF m).norm (hG m).norm]
    exact integral_mono ((hF m).sub (hG m)).norm ((hF m).norm.add (hG m).norm) (fun _ => norm_sub_le ..)
  · simpa only [zero_add] using (hfa t i K hK).add (hgb t i K hK)

private theorem normalized_zero {d s k : ℕ} (axes : Fin k → Fin d) :
    MovingHomotopyBound.homotopy k axes (0 : ExteriorHomotopy.Form (ProductKernel.Coord d → Fin s → ℂ) k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext t x
    cases h : t 0 <;> simp [MovingHomotopyBound.homotopy,ExteriorHomotopy.pair,h,
      ExteriorHomotopy.part_zero, ih, MovingHomotopyBound.componentOp, ProductKernel.operator]

theorem homotopy_zero {d s : ℕ} : productHomotopy (0 : FormClosure.Fields d s) = 0 := by
  have hw : MovingSolver.weight (0 : FormClosure.Fields d s) = 0 := by funext t x; simp [MovingSolver.weight]
  rw [productHomotopy,hw,normalized_zero]
  funext t x
  simp [unweight]

theorem compact_finite {d : ℕ} (I : Ideal (Poly d)) (L r : ℕ) (f : MovingSolver.Fields I L r)
    (hs : ∀ t, Continuous (f t)) (hc : ∀ t, HasCompactSupport (f t)) : Finite I L r f := by
  haveI := GraphCore.finite_compacts d
  apply (finite_iff ..).2
  refine ⟨fun t => (hs t).measurable, fun t => ?_⟩
  have hzero (x : WeakDolbeault.Space d) : size I L r x 0 = 0 := by
    simpa only [norm_zero,zero_smul,zero_mul] using size_smul I L r x (0:ℂ) 0
  have hcont : Continuous (GraphCore.sq I L r (f t)) :=
    ((size_continuous I L r).comp (continuous_id.prodMk (hs t))).pow 2
  apply hcont.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (hc t)
  intro x hx
  by_contra hab
  exact hx (by change size I L r x (f t x)^2 = 0; rw [image_eq_zero_of_nmem_tsupport hab, hzero]; norm_num)

end AD470.SolverPassage
