import AD470.PolarDerivatives
import AD470.GaussianKernelBounds

/-! The locally integrable Cauchy kernel tested against the real Wirtinger
derivative of an arbitrary compactly supported C¹ function. Integrals use
ordinary two-dimensional Lebesgue measure. -/
noncomputable section
open MeasureTheory Set Complex
open AD470.PolarDerivatives

namespace AD470.PolarFundamental

private theorem off_support {f : ℂ → ℂ} {z : ℂ} (hz : z ∉ tsupport f) :
    dbar f z = 0 := by simp [dbar, fderiv_of_not_mem_tsupport ℝ hz]

theorem compact_dbar {f : ℂ → ℂ} (hc : HasCompactSupport f) : HasCompactSupport (dbar f) := by
  apply hc.mono'
  intro z hz
  by_contra hn
  exact hz (off_support hn)

private theorem integrable_div_id {g : ℂ → ℂ} (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun z => g z / z) := by
  let u : ℂ → ℂ := fun z => (Real.exp (‖z‖^2/2) : ℂ) * g z
  have hu : Continuous u := by dsimp [u]; fun_prop
  have huc : HasCompactSupport u := hc.mul_left
  obtain ⟨M, hM⟩ := hu.bounded_above_of_compact_support huc
  have hi : Integrable (GaussianKernelBounds.radial (-1) 0) :=
    (integrable_smul_measure (c := ENNReal.ofReal Real.pi⁻¹) (by positivity)
      ENNReal.ofReal_ne_top).mp (GaussianKernelBounds.radial_mass 0 (q := -1) (by norm_num)).1
  apply (hi.const_mul M).mono' (hg.measurable.div measurable_id).aestronglyMeasurable
  filter_upwards with z
  have hm := hM z
  simp only [u,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le] at hm
  have he : M * GaussianKernelBounds.radial (-1) 0 z =
      M / Real.exp (‖z‖^2/2) * ‖z‖⁻¹ := by
    simp only [GaussianKernelBounds.radial,GaussianKernelBounds.half,pow_zero,one_mul,
      Real.rpow_neg_one]
    rw [show -‖z‖^2/2 = -(‖z‖^2/2) by ring, Real.exp_neg, div_eq_mul_inv]
    ring
  rw [he, norm_div, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (Real.exp_pos _)).mpr (by simpa [mul_comm] using hm))
    (inv_nonneg.mpr (norm_nonneg _))

private theorem open_interval {l u : ℝ} (h : l ≤ u) (F : ℝ → ℂ) :
    (∫ x in Ioo l u, F x) = ∫ x in l..u, F x := by
  rw [intervalIntegral.integral_of_le h, integral_Ioc_eq_integral_Ioo]

private theorem rectangle {F : ℝ × ℝ → ℂ} (h : Continuous F) (R : ℝ) :
    IntegrableOn F (Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) :=
  (h.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

theorem origin (f : ℂ → ℂ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    (∫ z : ℂ, dbar f z/z) = -(Real.pi : ℂ) * f 0 := by
  obtain ⟨R,hR,hS⟩ := hc.isBounded.subset_ball_lt 0 (0 : ℂ)
  let U : ℝ × ℝ → ℂ := fun p => dbar f (polar p.1 p.2) / unit p.2
  have hU : Continuous U := by
    exact ((continuous_dbar f hf).comp continuous_polar).div
      (by dsimp [unit]; fun_prop) (fun p => Complex.exp_ne_zero _)
  have hJ (r θ : ℝ) (hr : 0 < r) :
      r • (dbar f (Complex.polarCoord.symm (r,θ)) / Complex.polarCoord.symm (r,θ)) = U (r,θ) := by
    rw [Complex.real_smul, polar_symm]
    change _ = dbar f (polar r θ) / unit θ
    have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hu : unit θ ≠ 0 := Complex.exp_ne_zero _
    simp only [polar]
    field_simp
    ring
  have hn (r θ : ℝ) (hr : R ≤ r) : polar r θ ∉ tsupport f := by
    intro hz
    have hz' := hS hz
    rw [Metric.mem_ball, dist_zero_right, norm_polar, abs_of_nonneg (hR.le.trans hr)] at hz'
    exact (not_lt_of_ge hr) hz'
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hslice (r : ℝ) (hr : 0 < r) :
      (∫ θ in Ioo (-Real.pi) Real.pi, U (r,θ)) =
        (∫ θ in Ioo (-Real.pi) Real.pi, radial f r θ)/2 := by
    rw [open_interval hπ,open_interval hπ]
    have hpoint (θ : ℝ) : U (r,θ) = (radial f r θ + I/(r:ℂ)*angular f r θ)/2 := by
      rw [← hJ r θ hr, Complex.real_smul, polar_symm]
      exact polar_identity f hr θ
    simp_rw [hpoint]
    rw [intervalIntegral.integral_div,intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, angular_integral f hf, mul_zero, add_zero]
    · exact ((continuous_radial f hf).comp (continuous_const.prodMk continuous_id)).intervalIntegrable ..
    · exact (continuous_const.mul ((continuous_angular f hf).comp
        (continuous_const.prodMk continuous_id))).intervalIntegrable ..
  have hrad (θ : ℝ) : (∫ r in Ioo 0 R, radial f r θ) = -f 0 := by
    rw [open_interval hR.le, radial_integral f hf]
    have hzero : f (polar R θ) = 0 := Function.nmem_support.mp (fun hz => hn R θ le_rfl (subset_tsupport _ hz))
    rw [hzero]
    simp [polar]
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  calc
    _ = ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi, U p := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      exact fun p hp => hJ p.1 p.2 hp.1
    _ = ∫ p in Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi, U p := by
      apply setIntegral_eq_of_subset_of_forall_diff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo)
        (Set.prod_mono Ioo_subset_Ioi_self (Subset.rfl))
      intro p hp
      have hr : R ≤ p.1 := le_of_not_gt (fun h => hp.2 ⟨⟨hp.1.1,h⟩,hp.1.2⟩)
      simp [U, off_support (hn p.1 p.2 hr)]
    _ = ∫ r in Ioo 0 R, ∫ θ in Ioo (-Real.pi) Real.pi, U (r,θ) := by
      exact setIntegral_prod _ (rectangle hU R)
    _ = ∫ r in Ioo 0 R, (∫ θ in Ioo (-Real.pi) Real.pi, radial f r θ)/2 := by
      exact setIntegral_congr_fun measurableSet_Ioo (fun r hr => hslice r hr.1)
    _ = (∫ θ in Ioo (-Real.pi) Real.pi, ∫ r in Ioo 0 R, radial f r θ)/2 := by
      rw [integral_div, integral_integral_swap]
      simpa only [Measure.prod_restrict] using rectangle (continuous_radial f hf) R
    _ = _ := by
      simp_rw [hrad]
      rw [open_interval hπ, intervalIntegral.integral_const, Complex.real_smul]
      push_cast
      ring

theorem integrable_centered (f : ℂ → ℂ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (a : ℂ) :
    Integrable (fun z : ℂ => dbar f z / (z-a)) := by
  have h := integrable_div_id ((continuous_dbar f hf).comp (continuous_const.add continuous_id))
    ((compact_dbar hc).comp_homeomorph (Homeomorph.addLeft a))
  simpa [Function.comp_def, sub_eq_neg_add, add_assoc] using h.comp_add_left (-a)

theorem centered (f : ℂ → ℂ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (a : ℂ) :
    (∫ z : ℂ, dbar f z/(z-a)) = -(Real.pi : ℂ) * f a := by
  let g : ℂ → ℂ := fun z => f (a+z)
  have hg : ContDiff ℝ 1 g := hf.comp (contDiff_const.add contDiff_id)
  have hc' : HasCompactSupport g := hc.comp_homeomorph (Homeomorph.addLeft a)
  calc
    _ = ∫ x : ℂ, dbar f (a+x)/((a+x)-a) :=
      (integral_add_left_eq_self (fun z : ℂ => dbar f z/(z-a)) a).symm
    _ = ∫ x : ℂ, dbar g x/x := by
      apply integral_congr_ae
      filter_upwards with x
      rw [show dbar g x = _ from dbar_translate f a x (hf.differentiable le_rfl _)]
      simp
    _ = _ := by simpa [g] using origin g hg hc'

end AD470.PolarFundamental
