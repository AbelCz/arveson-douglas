import AD470.WeylKernel

/-! Weyl regularity of the weak scalar Dolbeault equations on the fixed
coefficient coordinates, with a globally defined representative. -/
noncomputable section
open Complex MeasureTheory Filter
open scoped ContDiff Convolution Topology
namespace AD470.Weyl
open WeakDolbeault DolbeaultMollify
attribute [local instance] DolbeaultMollify.flatHaar
variable {d : ℕ}

private theorem smooth_assoc (f b c : Space d → ℂ) (hf : LocallyIntegrable f (ProductKernel.flat d))
    (hb : Continuous b) (hc : Continuous c) (hB : HasCompactSupport b) (hC : HasCompactSupport c) :
    smooth (smooth f b) c = smooth f (smooth b c) := by
  let A := ContinuousLinearMap.mul ℝ ℂ
  let B := ContinuousLinearMap.mul ℝ ℝ
  let μ := ProductKernel.flat d
  have hn : LocallyIntegrable (fun x => ‖f x‖) μ := fun x =>
    (hf x).imp fun _ h => ⟨h.1,h.2.norm⟩
  have hnorm : Continuous ((fun x => ‖b x‖) ⋆[B,μ] fun x => ‖c x‖) :=
    hC.norm.continuous_convolution_right B hb.norm.locallyIntegrable hc.norm
  have hcompact : HasCompactSupport ((fun x => ‖b x‖) ⋆[B,μ] fun x => ‖c x‖) :=
    hB.norm.convolution B hC.norm
  funext x
  exact convolution_assoc A A A A (fun u v w => mul_assoc u v w) hf.aestronglyMeasurable
    hb.aestronglyMeasurable hc.aestronglyMeasurable
    (Eventually.of_forall (hB.convolutionExists_right A hf hb))
    (Eventually.of_forall (hC.norm.convolutionExists_right B hb.norm.locallyIntegrable hc.norm))
    (hcompact.convolutionExists_right B hn hnorm x)

private theorem smooth_comm (b c : Space d → ℂ) : smooth b c = smooth c b := by
  funext x
  rw [smooth, convolution_eq_swap,smooth,convolution_def]
  exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)

private theorem commute_avg (f b : Space d → ℂ) (hf : LocallyIntegrable f (ProductKernel.flat d))
    (hb : Continuous b) (hB : HasCompactSupport b) (m : ℕ) :
    MollifyApprox.avg m (smooth f b) = smooth (MollifyApprox.avg m f) b := by
  let c (x : Space d) : ℂ := (MollifyApprox.bump d m).normed (ProductKernel.flat d) x
  have hc : Continuous c := Complex.continuous_ofReal.comp (MollifyApprox.bump d m).continuous_normed
  have hC : HasCompactSupport c :=
    (MollifyApprox.bump d m).hasCompactSupport_normed.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  rw [MollifyApprox.avg_on_scalar,MollifyApprox.avg_on_scalar]
  change smooth (smooth f b) c = smooth (smooth f c) b
  rw [smooth_assoc f b c hf hb hc hB hC,smooth_assoc f c b hf hc hb hC hB,smooth_comm b c]

theorem entire_representative (f : Space d → ℂ) (hf : LocallyIntegrable f (ProductKernel.flat d))
    (hw : ∀ j, WeakPartial (ProductKernel.flat d) j f 0) :
    ∃ F : Space d → ℂ, Differentiable ℂ F ∧ F =ᵐ[ProductKernel.flat d] f := by
  let F := smooth f (kernel d)
  have hF : Differentiable ℂ F := entire_smooth f _ hf hw (kernel_smooth d) (kernel_compact d)
  refine ⟨F,hF,?_⟩
  have he (m : ℕ) (x : Space d) : MollifyApprox.avg m F x = MollifyApprox.avg m f x := by
    rw [show MollifyApprox.avg m F = smooth (MollifyApprox.avg m f) (kernel d)
      from commute_avg f _ hf (kernel_smooth d).continuous (kernel_compact d) m]
    exact reproduces _ (entire_avg f hf hw m) x
  filter_upwards [MollifyApprox.avg_ae f hf, MollifyApprox.avg_ae F hF.continuous.locallyIntegrable]
    with x hx hFx
  exact tendsto_nhds_unique (hFx.congr (fun m => he m x)) hx

/-- One common null set suffices for all coefficients at a finite stage. -/
theorem vector_representative {s : ℕ} (f : Space d → Fin s → ℂ)
    (hf : ∀ i, LocallyIntegrable (fun x => f x i) (ProductKernel.flat d))
    (hw : ∀ i j, WeakPartial (ProductKernel.flat d) j (fun x => f x i) 0) :
    ∃ F : Space d → Fin s → ℂ, Differentiable ℂ F ∧ F =ᵐ[ProductKernel.flat d] f := by
  choose F hF he using fun i => entire_representative _ (hf i) (hw i)
  refine ⟨fun x i => F i x, differentiable_pi.mpr hF, ?_⟩
  filter_upwards [ae_all_iff.mpr he] with x hx
  exact funext hx

end AD470.Weyl
