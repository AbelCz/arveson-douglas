import AD470.GraphCore

/-! Strong convergence in moving Gaussian energy implies convergence of the
regular distributions on each compact subset, and weak Dolbeault rows are
closed under componentwise local L¹ convergence. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators ContDiff
namespace AD470.WeakClosure
open WeakDolbeault FixedComplex GraphCore

theorem localL1_of_energy_limit {k : ℕ} (I : Ideal (Poly k)) (L n : ℕ)
    (f : ℕ → Space k → Coeff I L n) (hm : ∀ m, Measurable (f m))
    (hf : ∀ m, Integrable (sq I L n (f m)) (ProductKernel.flat k))
    (hlim : Tendsto (fun m => ∫ x, sq I L n (f m) x ∂ProductKernel.flat k) atTop (𝓝 0))
    (K : Set (Space k)) (hK : IsCompact K) :
    Tendsto (fun m => ∫ x in K, ‖f m x‖ ∂ProductKernel.flat k) atTop (𝓝 0) := by
  let μ := ProductKernel.flat k
  haveI := finite_compacts k
  haveI : IsFiniteMeasure (μ.restrict K) := ⟨by simpa [μ] using hK.measure_lt_top (μ := ProductKernel.flat k)⟩
  obtain ⟨C,hC,hv⟩ := compact_comparison I L n K hK
  let A := (∫ _ : Space k in K, (1:ℝ) ∂μ) ^ (1 / (2:ℝ))
  have hA : 0 ≤ A := Real.rpow_nonneg (integral_nonneg fun _ => zero_le_one) _
  have hb (m : ℕ) : (∫ x in K, ‖f m x‖ ∂μ) ≤
      Real.sqrt (C^2 * ∫ x, sq I L n (f m) x ∂μ) * A := by
    have hi := memLp_compact I L n (f m) (hm m) (hf m) K hK
    have hsq : (∫ x in K, ‖f m x‖^2 ∂μ) ≤ C^2 * ∫ x, sq I L n (f m) x ∂μ := by
      rw [← integral_const_mul]
      refine (integral_mono_ae (hi.integrable_norm_pow (by norm_num)) ((hf m).integrableOn.const_mul (C^2)) ?_).trans ?_
      · filter_upwards [ae_restrict_mem (μ := μ) hK.measurableSet] with x hx
        simpa only [GraphCore.sq,mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hv _ hx (f m x)).2 2
      · exact setIntegral_le_integral ((hf m).const_mul _) (Eventually.of_forall fun x =>
          mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ.restrict K) (f := fun x => ‖f m x‖)
      (g := fun _ => (1:ℝ)) Real.HolderConjugate.two_two (by simpa using hi.norm)
      (memLp_const (1:ℝ))
    simp only [Real.norm_of_nonneg (norm_nonneg _),norm_one,mul_one,Real.one_rpow,Real.rpow_two,one_pow] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hA)
    simpa only [Real.sqrt_eq_rpow] using Real.sqrt_le_sqrt hsq
  apply squeeze_zero (fun m => integral_nonneg (fun _ => norm_nonneg _)) hb
  simpa [μ] using (((hlim.const_mul (C^2)).sqrt).mul_const A)

theorem test_limit {k : ℕ} {μ : Measure (Space k)} (f : ℕ → Space k → ℂ) (g : Space k → ℂ)
    (hf : ∀ m, LocallyIntegrable (f m) μ) (hg : LocallyIntegrable g μ)
    (hlim : ∀ K : Set (Space k), IsCompact K →
      Tendsto (fun m => ∫ x in K, ‖f m x-g x‖ ∂μ) atTop (𝓝 0))
    (φ : Space k → ℂ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun m => ∫ x, f m x * φ x ∂μ) atTop (𝓝 (∫ x, g x * φ x ∂μ)) := by
  let K := tsupport φ
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hφ
  rw [← tendsto_sub_nhds_zero_iff,tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) (g := fun m => B * ∫ x in K, ‖f m x-g x‖ ∂μ)
  · intro m
    rw [← integral_sub (integrable_test (hf m) hφ hc) (integrable_test hg hφ hc)]
    simp_rw [← sub_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
      (f := fun x => (f m x - g x)*φ x) (fun x hx => by simp [image_eq_zero_of_nmem_tsupport hx])]
    rw [← integral_const_mul]
    have hi := ((hf m).sub hg).integrableOn_isCompact hc
    apply norm_integral_le_of_norm_le (hi.norm.const_mul _)
    exact Eventually.of_forall fun x => by
      simp only [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)).trans_eq (mul_comm ..)
  · simpa using (hlim K hc).const_mul B

theorem weakRow_closed {k : ℕ} {μ : Measure (Space k)}
    (f : ℕ → Fin k → Space k → ℂ) (g : ℕ → Space k → ℂ)
    (a : Fin k → Space k → ℂ) (b : Space k → ℂ)
    (hf : ∀ m j, LocallyIntegrable (f m j) μ) (hg : ∀ m, LocallyIntegrable (g m) μ)
    (ha : ∀ j, LocallyIntegrable (a j) μ) (hb : LocallyIntegrable b μ)
    (h : ∀ m, WeakRow μ (f m) (g m))
    (hlf : ∀ j K, IsCompact K → Tendsto (fun m => ∫ x in K, ‖f m j x-a j x‖ ∂μ) atTop (𝓝 0))
    (hlg : ∀ K, IsCompact K → Tendsto (fun m => ∫ x in K, ‖g m x-b x‖ ∂μ) atTop (𝓝 0)) :
    WeakRow μ a b := by
  intro φ hφ hc
  have hleft := tendsto_finset_sum Finset.univ (fun j _ => test_limit (fun m => f m j) (a j)
    (fun m => hf m j) (ha j) (hlf j) (dbarCoord j φ) (partial_continuous j hφ) (partial_compact j hc))
  have hright := (test_limit g b hg hb hlg φ hφ.continuous hc).neg
  exact tendsto_nhds_unique hleft (hright.congr (fun m => (h m φ hφ hc).symm))

end AD470.WeakClosure
