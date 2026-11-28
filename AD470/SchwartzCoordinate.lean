import AD470.SchwartzKernel
import AD470.SchwartzIntegral

noncomputable section
open MeasureTheory Complex
open scoped ComplexConjugate SchwartzMap ContDiff
namespace AD470.SchwartzKernel
open GaussianKernelBounds

variable {k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

def twisted (j : Fin k) (f : Coord k → F) (u : ℂ) (x : Coord k) :=
  phase (x j) u • f (x - Pi.single j u)

theorem smooth_twisted (j : Fin k) (f : SchwartzMap (Coord k) F) :
    ContDiff ℝ ∞ (Function.uncurry (twisted j f)) := by
  have hp : ContDiff ℝ ∞ (fun p : ℂ × Coord k => phase (p.2 j) p.1) := by
    have hs : ContDiff ℝ ∞ circle := Complex.contDiff_exp.comp (ofRealCLM.contDiff.mul contDiff_const)
    have hj : ContDiff ℝ ∞ (fun p : ℂ × Coord k => p.2 j) :=
      (ContinuousLinearMap.proj j : Coord k →L[ℝ] ℂ).contDiff.comp contDiff_snd
    have hu : ContDiff ℝ ∞ (fun p : ℂ × Coord k => conj p.1) := conjCLE.contDiff.comp contDiff_fst
    exact hs.comp (imCLM.contDiff.comp (hj.mul hu)).neg
  have hshift : ContDiff ℝ ∞ (fun p : ℂ × Coord k => p.2 - Pi.single j p.1) :=
    contDiff_snd.sub ((ContinuousLinearMap.single ℝ (fun _ : Fin k => ℂ) j).contDiff.comp contDiff_fst)
  change ContDiff ℝ ∞ (fun p : ℂ × Coord k => phase (p.2 j) p.1 • f (p.2 - Pi.single j p.1))
  exact (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] F →L[ℝ] F).isBoundedBilinearMap.contDiff.comp
    (hp.prodMk (f.smooth'.comp hshift))

theorem smooth_slice (j : Fin k) (f : SchwartzMap (Coord k) F) (u : ℂ) :
    ContDiff ℝ ∞ (twisted j f u) :=
  by
    have h := (smooth_twisted j f).comp ((contDiff_const (c := u)).prodMk (contDiff_id (E := Coord k)))
    exact h

def seminormBound (m n : ℕ) (f : SchwartzMap (Coord k) F) :=
  2^m * (Finset.Iic (m,n)).sup (schwartzSeminormFamily ℂ (Coord k) F) f

theorem seminormBound_nonneg (m n : ℕ) (f : SchwartzMap (Coord k) F) : 0 ≤ seminormBound m n f := by
  unfold seminormBound
  positivity

theorem translated_weight (j : Fin k) (u : ℂ) (x : Coord k) (m : ℕ) :
    ‖x‖^m ≤ (1+‖x-Pi.single j u‖)^m * (1+‖u‖)^m := by
  rw [← mul_pow]
  have h := norm_add_le (x-Pi.single j u) (Pi.single j u)
  rw [sub_add_cancel,Pi.norm_single] at h
  apply pow_le_pow_left₀ (norm_nonneg _) _ m
  nlinarith [norm_nonneg (x-Pi.single j u),norm_nonneg u,
    mul_nonneg (norm_nonneg (x-Pi.single j u)) (norm_nonneg u)]

theorem twisted_bound (j : Fin k) (f : SchwartzMap (Coord k) F) (m n : ℕ) (u : ℂ) (x : Coord k) :
    ‖x‖^m * ‖iteratedFDeriv ℝ n (twisted j f u) x‖ ≤
      2^n * seminormBound m n f * (1+‖u‖)^(m+n) := by
  let p := fun y : Coord k => phase (y j) u
  let g := fun y : Coord k => f (y-Pi.single j u)
  have hp : ContDiff ℝ ∞ p :=
    (show ContDiff ℝ ∞ circle from Complex.contDiff_exp.comp (ofRealCLM.contDiff.mul contDiff_const)).comp
      (argument j u).contDiff
  have hg : ContDiff ℝ ∞ g := f.smooth'.comp (contDiff_id.sub contDiff_const)
  have h := norm_iteratedFDeriv_smul_le hp hg x (n := n) (by exact_mod_cast (le_top : (n : ENat) ≤ ⊤))
  apply (mul_le_mul_of_nonneg_left h (pow_nonneg (norm_nonneg _) _)).trans
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * (seminormBound m n f * (1+‖u‖)^(m+n)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ n := Finset.mem_range_succ_iff.mp hi
      have hphase : ‖iteratedFDeriv ℝ i p x‖ ≤ (1+‖u‖)^n :=
        (phase_bound j u i x).trans ((pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖u‖ ≤ 1+‖u‖) i).trans
          (pow_le_pow_right₀ (by linarith [norm_nonneg u]) hi'))
      have hg' : iteratedFDeriv ℝ (n-i) g x = iteratedFDeriv ℝ (n-i) f (x-Pi.single j u) :=
        iteratedFDeriv_comp_sub _ _ _
      have hs : (1+‖x-Pi.single j u‖)^m * ‖iteratedFDeriv ℝ (n-i) g x‖ ≤ seminormBound m n f := by
        rw [hg']
        exact SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (m,n)) le_rfl (Nat.sub_le ..) f _
      calc
        _ ≤ ((1+‖x-Pi.single j u‖)^m * (1+‖u‖)^m) *
            ((n.choose i : ℝ) * (1+‖u‖)^n * ‖iteratedFDeriv ℝ (n-i) g x‖) := by
          gcongr
          · exact translated_weight j u x m
        _ = (n.choose i : ℝ) * (((1+‖x-Pi.single j u‖)^m * ‖iteratedFDeriv ℝ (n-i) g x‖) *
            (1+‖u‖)^(m+n)) := by rw [pow_add]; ring
        _ ≤ _ := by gcongr
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      ring

def integrand (K : Kind) (j : Fin k) (f : Coord k → F) (u : ℂ) (x : Coord k) :=
  amplitude K u • twisted j f u x

theorem integrand_deriv (K : Kind) (j : Fin k) (f : SchwartzMap (Coord k) F)
    (n : ℕ) (u : ℂ) (x : Coord k) :
    iteratedFDeriv ℝ n (integrand K j f u) x =
      amplitude K u • iteratedFDeriv ℝ n (twisted j f u) x :=
  iteratedFDeriv_const_smul_apply' ((smooth_slice j f u).of_le (by exact_mod_cast (le_top : (n : ENat) ≤ ⊤))).contDiffAt

theorem integrand_bound (K : Kind) (j : Fin k) (f : SchwartzMap (Coord k) F) (m n : ℕ) (u : ℂ) (x : Coord k) :
    ‖x‖^m * ‖iteratedFDeriv ℝ n (integrand K j f u) x‖ ≤
      (2^n * seminormBound m n f) * radial K.q (m+n) u := by
  rw [integrand_deriv, norm_smul (β := (Coord k [×n]→L[ℝ] F)), ← amplitude_profile]
  simpa only [mul_comm, mul_left_comm,mul_assoc] using
    mul_le_mul_of_nonneg_right (twisted_bound j f m n u x) (norm_nonneg (amplitude K u))

private theorem q_gt (K : Kind) : -2 < K.q := by cases K <;> norm_num [Kind.q]

private theorem deriv_meas (K : Kind) (j : Fin k) (f : SchwartzMap (Coord k) F)
    (n : ℕ) (x : Coord k) :
    AEStronglyMeasurable (fun u => iteratedFDeriv ℝ n (integrand K j f u) x) area := by
  simp_rw [integrand_deriv]
  have h := (SchwartzIntegral.joint_iterated (smooth_twisted j f) n).continuous
  exact (measurable_amplitude K).stronglyMeasurable.aestronglyMeasurable.smul
    (h.comp (continuous_id.prodMk (continuous_const (y := x)))).aestronglyMeasurable

def average (K : Kind) (j : Fin k) (f : Coord k → F) (x : Coord k) :=
  ∫ u, integrand K j f u x ∂area

variable [CompleteSpace F]

theorem taylor_average (K : Kind) (j : Fin k) (f : SchwartzMap (Coord k) F) :
    HasFTaylorSeriesUpTo ∞ (average K j f)
      (fun x n => ∫ u, iteratedFDeriv ℝ n (integrand K j f u) x ∂area) := by
  apply SchwartzIntegral.taylor _ _ (fun u => (smooth_slice j f u).const_smul _) (deriv_meas K j f)
  intro n
  refine ⟨_, ((radial_mass n (q_gt K)).1).const_mul (2^n * seminormBound 0 n f), ?_⟩
  intro u x
  simpa only [pow_zero,one_mul,zero_add] using integrand_bound K j f 0 n u x

theorem average_bound (K : Kind) (j : Fin k) (f : SchwartzMap (Coord k) F) (m n : ℕ) (x : Coord k) :
    ‖x‖^m * ‖iteratedFDeriv ℝ n (average K j f) x‖ ≤
      (2^n * seminormBound m n f) * mass (m+n) K.q := by
  have h := (taylor_average K j f).eq_iteratedFDeriv (m := n) (by exact_mod_cast (le_top : (n : ENat) ≤ ⊤)) x
  rw [← h]
  apply (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (pow_nonneg (norm_nonneg x) _)).trans
  rw [← integral_const_mul, ← (radial_mass (m+n) (q_gt K)).2, ← integral_const_mul]
  apply integral_mono_of_nonneg (.of_forall (fun _ => by positivity))
    ((radial_mass _ (q_gt K)).1.const_mul _)
  exact .of_forall (fun u => integrand_bound K j f m n u x)

omit [CompleteSpace F] in
theorem integrable_integrand (K : Kind) (j : Fin k) (f : SchwartzMap (Coord k) F) (x : Coord k) :
    Integrable (fun u => integrand K j f u x) area := by
  have hm : AEStronglyMeasurable (fun u => integrand K j f u x) area :=
    (measurable_amplitude K).stronglyMeasurable.aestronglyMeasurable.smul
      ((smooth_twisted j f).continuous.comp (continuous_id.prodMk (continuous_const (y := x)))).aestronglyMeasurable
  apply ((radial_mass 0 (q_gt K)).1.const_mul (seminormBound 0 0 f)).mono' hm
  filter_upwards with u
  simpa using integrand_bound K j f 0 0 u x

/-- The normalized coordinate average as a continuous complex-linear operator
on the full Schwartz space. The finite set of input seminorms and their
constants depend only on the output orders and the choice of kernel. -/
def coordinateCLM (K : Kind) (j : Fin k) :
    SchwartzMap (Coord k) F →L[ℂ] SchwartzMap (Coord k) F :=
  SchwartzMap.mkCLM (average K j)
    (fun f g x => by
      change (∫ u, integrand K j (f+g) u x ∂area) = _ + _
      simp only [integrand, twisted, SchwartzMap.add_apply, smul_add]
      exact integral_add (integrable_integrand K j f x) (integrable_integrand K j g x))
    (fun c f x => by
      change (∫ u, integrand K j (c • f) u x ∂area) = c • _
      simp only [integrand,twisted,SchwartzMap.smul_apply]
      simp_rw [smul_comm _ c]
      exact integral_smul _ _)
    (fun f => (taylor_average K j f).contDiff)
    (fun ⟨m,n⟩ => by
      have hpos : 0 ≤ mass (m+n) K.q := by
        rw [← (radial_mass (m+n) (q_gt K)).2]
        exact integral_nonneg (fun u => radial_nonneg _ _ u)
      refine ⟨Finset.Iic (m,n), 2^n * 2^m * mass (m+n) K.q, by positivity, fun f x => ?_⟩
      simpa only [seminormBound,mul_comm,mul_left_comm,mul_assoc] using average_bound K j f m n x)

omit [CompleteSpace F] in
theorem average_eq_kernel (K : Kind) (j : Fin k) (f : Coord k → F) (x : Coord k) :
    average K j f x = ∫ w, K.kernel (x j) w • f (Function.update x j w) ∂area := by
  have hw (u : ℂ) : Function.update x j (x j-u) = x-Pi.single j u := by
    funext i
    by_cases hi : i=j
    · subst i; simp
    · simp [Function.update_of_ne hi, Pi.single_eq_of_ne hi]
  calc
    average K j f x = ∫ u, K.kernel (x j) (x j-u) • f (Function.update x j (x j-u)) ∂area := by
      simp only [average,integrand,twisted,normalized_displacement,hw,mul_smul]
    _ = _ := by
      simp only [area,integral_smul_measure]
      exact congrArg _ (integral_sub_left_eq_self (fun w => K.kernel (x j) w • f (Function.update x j w)) volume (x j))

/-- Evaluating the Schwartz operator recovers the original normalized kernel
on the coordinate line through x, with every other coordinate fixed. -/
theorem coordinateCLM_apply (K : Kind) (j : Fin k) (f : SchwartzMap (Coord k) F) (x : Coord k) :
    coordinateCLM K j f x = ∫ w, K.kernel (x j) w • f (Function.update x j w) ∂area :=
  average_eq_kernel K j f x

omit [CompleteSpace F] in
theorem integrable_deriv (K : Kind) (j : Fin k) (f : SchwartzMap (Coord k) F) (n : ℕ) (x : Coord k) :
    Integrable (fun u => iteratedFDeriv ℝ n (integrand K j f u) x) area := by
  apply ((radial_mass n (q_gt K)).1.const_mul (2^n * seminormBound 0 n f)).mono' (deriv_meas K j f n x)
  exact .of_forall (fun u => by simpa using integrand_bound K j f 0 n u x)

end AD470.SchwartzKernel
