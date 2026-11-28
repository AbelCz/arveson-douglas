import AD470.SolverEnergy
import AD470.HomotopyAE

/-! Componentwise weak-graph convergence from strong convergence in the
moving Gaussian energy, both before and after the actual product homotopy. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal BigOperators
namespace AD470.SolverContinuity
open MovingSolver SolverEnergy
variable {d : ℕ} (I : Ideal (Poly d)) (L r : ℕ)
variable {a : ℕ → Fields I L r} {f : Fields I L r}

theorem converges (ha : ∀ m, SolverEnergy.Finite I L r (a m)) (hf : SolverEnergy.Finite I L r f)
    (h : EnergyConverges I L r a f) : FormClosure.Converges a f := by
  intro t i K hK
  let v (m : ℕ) := (a m-f) t
  have hv m := (finite_iff I L r _).mp (finite_sub I L r _ _ (ha m) hf)
  have hm (m : ℕ) : Measurable (v m) := (hv m).1 t
  have hi (m : ℕ) : Integrable (GraphCore.sq I L r (v m)) (ProductKernel.flat d) := (hv m).2 t
  have hlim := WeakClosure.localL1_of_energy_limit I L r v hm hi (h t) K hK
  apply squeeze_zero (fun m => integral_nonneg fun x => norm_nonneg _) _ hlim
  intro m
  apply integral_mono_of_nonneg (Eventually.of_forall (fun x => norm_nonneg _))
    (((GraphCore.locallyIntegrable_of_energy I L r (v m) (hm m) (hi m)).integrableOn_isCompact hK).norm)
  exact Eventually.of_forall fun x => norm_le_pi_norm (v m x) i

private theorem norm_eq_sqrt (g : Fields I L r) :
    MovingSolver.norm I L r g = Real.sqrt (total I L r g).toReal := by
  rw [MovingSolver.norm,← ENNReal.toReal_rpow,Real.sqrt_eq_rpow]

theorem homotopy_energy_converges (ha : ∀ m, SolverEnergy.Finite I L r (a m))
    (hf : SolverEnergy.Finite I L r f) (h : EnergyConverges I L r a f) :
    EnergyConverges I L r (fun m => productHomotopy (a m)) (productHomotopy f) := by
  let v (m : ℕ) := a m - f
  let w (m : ℕ) := productHomotopy (v m)
  have hv (m : ℕ) := finite_sub I L r _ _ (ha m) hf
  have hw (m : ℕ) : SolverEnergy.Finite I L r (w m) := finite_homotopy I L r _ (hv m)
  have he : Tendsto (fun m => (total I L r (v m)).toReal) atTop (𝓝 0) := by
    have hh := tendsto_finset_sum Finset.univ (fun t _ => h t)
    simpa only [total_toReal I L r _ (hv _),v,Pi.sub_apply,Finset.sum_const_zero] using hh
  have hn : Tendsto (fun m => MovingSolver.norm I L r (v m)) atTop (𝓝 0) := by
    simpa only [norm_eq_sqrt,Real.sqrt_zero] using he.sqrt
  have hH : Tendsto (fun m => MovingSolver.norm I L r (w m)) atTop (𝓝 0) := by
    apply squeeze_zero (fun m => ENNReal.toReal_nonneg) (fun m =>
      productHomotopy_norm_le I L r (v m) (hv m).1 (hv m).2)
    simpa using hn.const_mul (MovingHomotopyBound.bound I L r d).toReal
  have hwlim : Tendsto (fun m => (total I L r (w m)).toReal) atTop (𝓝 0) := by
    simpa only [norm_eq_sqrt, Real.sq_sqrt ENNReal.toReal_nonneg, zero_pow (by decide : 2 ≠ 0)]
      using hH.pow 2
  intro t
  apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) _ hwlim
  intro m
  rw [total_toReal I L r _ (hw m)]
  apply le_trans _ (Finset.single_le_sum (f := fun t => ∫ x, GraphCore.sq I L r (w m t) x
    ∂ProductKernel.flat d) (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ t))
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [HomotopyAE.productHomotopy_sub L r I (a m) f (ha m).1 hf.1 (ha m).2 hf.2 t]
    with x hx
  exact congrArg (fun y => GraphCore.size I L r x y ^ 2) hx.symm

theorem homotopy_converges (ha : ∀ m, SolverEnergy.Finite I L r (a m))
    (hf : SolverEnergy.Finite I L r f) (h : EnergyConverges I L r a f) :
    FormClosure.Converges (fun m => productHomotopy (a m)) (productHomotopy f) :=
  converges I L r (fun m => finite_homotopy I L r _ (ha m)) (finite_homotopy I L r _ hf)
    (homotopy_energy_converges I L r ha hf h)

end AD470.SolverContinuity
