import AD470.BallTaylor
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Real smoothness of a scalar holomorphic function on an open subset of
a finite product of complex lines, via its polydisk Cauchy formula. -/
noncomputable section
open Set Metric MeasureTheory Complex
open scoped ContDiff Topology
namespace AD470.CechLift.Regularity
abbrev X (d : ℕ) := Fin d → ℂ
private def boundary (d : ℕ) (R : ℝ) := {x : X d | ∀ i, x i ∈ sphere 0 R}
private instance (d : ℕ) (R : ℝ) : CompactSpace (boundary d R) :=
  isCompact_iff_compactSpace.mp (isCompact_pi_infinite (fun _ => isCompact_sphere 0 R))
private abbrev B (d : ℕ) (R : ℝ) := C(boundary d R, ℂ)
variable {d : ℕ} {R : ℝ}

private def parametrization (hR : 0 < R) (θ : Fin d → ℝ) : boundary d R :=
  ⟨torusMap 0 (fun _ => R) θ,fun i => by
    simp [mem_sphere,torusMap,Complex.norm_exp_ofReal_mul_I,abs_of_pos hR]⟩

private theorem continuous_param (hR : 0 < R) :
    Continuous (parametrization (d := d) hR) :=
  (BallTaylor.torus_continuous d R).subtype_mk _

private def jac (R : ℝ) (θ : Fin d → ℝ) : ℂ :=
  ∏ i, (R:ℂ)*Complex.exp ((θ i:ℂ)*I)*I

private theorem jac_cont (d : ℕ) (R : ℝ) : Continuous (jac (d := d) R) := by
  unfold jac
  fun_prop

private theorem jac_norm (hR : 0 < R) (θ : Fin d → ℝ) : ‖jac R θ‖=R^d := by
  simp [jac,norm_prod,norm_mul,Complex.norm_I,Complex.norm_exp_ofReal_mul_I,abs_of_pos hR]

private def box (d : ℕ) := Icc (0 : Fin d → ℝ) (fun _ => 2*Real.pi)

private def integralBoundary (hR : 0 < R) : B d R →L[ℝ] ℂ := by
  let F (g : B d R) := fun θ : Fin d → ℝ => jac R θ * g (parametrization hR θ)
  have hi g : IntegrableOn (F g) (box d) := ((jac_cont d R).mul
    (g.continuous.comp (continuous_param hR))).continuousOn.integrableOn_compact isCompact_Icc
  let A : B d R →ₗ[ℝ] ℂ :=
    { toFun := fun g => ∫ θ in box d, F g θ
      map_add' := fun g h => by simp only [F,ContinuousMap.add_apply,mul_add]; exact integral_add (hi g) (hi h)
      map_smul' := fun c g => by simp [F,Complex.real_smul,mul_left_comm,integral_const_mul] }
  refine A.mkContinuous ((volume (box d)).toReal * R^d) (fun g => ?_)
  apply (norm_setIntegral_le_of_norm_le_const (s := box d) measure_Icc_lt_top
    (C := R^d*‖g‖) (fun θ _ => ?_)).trans_eq (by change R^d*‖g‖*(volume (box d)).toReal=_; ring)
  change ‖jac R θ * g (parametrization hR θ)‖ ≤ _
  rw [norm_mul,jac_norm hR]
  exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (pow_nonneg hR.le _)

private def coord (d : ℕ) (R : ℝ) (i : Fin d) : B d R :=
  ⟨fun z => z.val i,(continuous_apply i).comp continuous_subtype_val⟩

private def den (R : ℝ) (i : Fin d) (w : X d) : B d R :=
  coord d R i - (algebraMap ℂ (B d R)) (w i)

private theorem den_unit (i : Fin d) (w : X d) (hw : ‖w i‖ < R) : IsUnit (den R i w) := by
  apply (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr
  intro z
  change z.val i - w i ≠ 0
  apply sub_ne_zero.mpr
  intro he
  have hz : ‖z.val i‖ = R := by simpa [mem_sphere] using z.property i
  exact hw.ne (he ▸ hz)


private theorem den_inv (i : Fin d) (w : X d) (hw : ‖w i‖ < R) (z : boundary d R) :
    Ring.inverse (den R i w) z = (z.val i - w i)⁻¹ := by
  have hh := congrArg (fun g : B d R => g z) (Ring.inverse_mul_cancel _ (den_unit i w hw))
  change Ring.inverse (den R i w) z * (z.val i - w i) = 1 at hh
  exact eq_inv_of_mul_eq_one_left hh

private theorem den_smooth (R : ℝ) (i : Fin d) : ContDiff ℝ ∞ (den R i) :=
  contDiff_const.sub (((algebraMapCLM ℂ (B d R)).restrictScalars ℝ).contDiff.comp
    (ContinuousLinearMap.proj i : X d →L[ℝ] ℂ).contDiff)

private theorem centered (hR : 0 < R) (f : X d → ℂ) (hf : DifferentiableOn ℂ f (BallTaylor.disc R)) :
    ContDiffAt ℝ ∞ f 0 := by
  let g : B d R := ⟨fun z => f z.val,hf.continuousOn.comp_continuous continuous_subtype_val
    (fun z i => le_of_eq (by simpa [mem_sphere] using z.property i))⟩
  let K (w : X d) : B d R := (∏ i, Ring.inverse (den R i w)) * g
  have hK : ContDiffAt ℝ ∞ K 0 := by
    apply ContDiffAt.mul _ contDiffAt_const
    apply contDiffAt_prod
    intro i _
    obtain ⟨u,hu⟩ := den_unit i (0:X d) (by simpa using hR)
    exact ((hu ▸ contDiffAt_ringInverse ℝ u).comp _ (den_smooth R i).contDiffAt)
  let c : ℂ := (2*Real.pi*I)^d
  have hc : c ≠ 0 := pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
  have hloc : (fun w => c⁻¹ * (integralBoundary hR) (K w)) =ᶠ[𝓝 (0:X d)] f := by
    filter_upwards [Metric.ball_mem_nhds (0:X d) hR] with w hw
    have hw' (i) : ‖w i‖ < R := (norm_le_pi_norm w i).trans_lt (by simpa [mem_ball] using hw)
    have he : (integralBoundary hR) (K w) =
        torusIntegral (fun z => (∏ i, (z i - w i)⁻¹)*f z) 0 (fun _ => R) := by
      change (∫ θ in box d, jac R θ * (K w) (parametrization hR θ)) = _
      unfold torusIntegral
      apply setIntegral_congr_fun measurableSet_Icc
      intro θ _
      simp only [K,ContinuousMap.mul_apply,ContinuousMap.prod_apply,den_inv _ _ (hw' _),g,ContinuousMap.coe_mk,smul_eq_mul]
      rfl
    rw [he,BallTaylor.torus_cauchy hR w hw' f hf]
    change c⁻¹ * (c * f w) = f w
    rw [inv_mul_cancel_left₀ hc]
  exact (contDiffAt_const.mul ((integralBoundary hR).contDiff.contDiffAt.comp _ hK)).congr_of_eventuallyEq hloc.symm

/-- In finite complex coordinates, differentiability on an open set implies
real C∞ regularity at every point, including dimension zero. -/
theorem smooth_at {S : Set (X d)} (hS : IsOpen S) {f : X d → ℂ} (hf : DifferentiableOn ℂ f S)
    {x : X d} (hx : x ∈ S) : ContDiffAt ℝ ∞ f x := by
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp hS x hx
  let g (v : X d) := f (x+v)
  have hg : DifferentiableOn ℂ g (BallTaylor.disc (ε/2)) := by
    apply hf.comp ((differentiable_const x).add differentiable_id).differentiableOn
    intro z hz
    apply he
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
    exact ((pi_norm_le_iff_of_nonneg (half_pos hε).le).mpr hz).trans_lt (half_lt_self hε)
  have hc := centered (half_pos hε) g hg
  have h0 : ContDiffAt ℝ ∞ g (x-x) := by simpa using hc
  have hsub : ContDiffAt ℝ ∞ (fun y : X d => y-x) x := contDiffAt_id.sub contDiffAt_const
  have hcomp : ContDiffAt ℝ ∞ (g ∘ (fun y : X d => y-x)) x := ContDiffAt.comp (f := fun y : X d => y-x) x h0 hsub
  simpa [g,Function.comp_def,add_comm x] using hcomp

end AD470.CechLift.Regularity
