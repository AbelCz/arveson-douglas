import AD470.SchwartzCoordinate

/-! The coordinate kernel commutes on Schwartz functions with every transverse
directional derivative and with multiplication by a transverse coordinate. -/
noncomputable section
open MeasureTheory Complex
open scoped ComplexConjugate SchwartzMap ContDiff
namespace AD470.SchwartzKernel
open GaussianKernelBounds
variable {k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem integrand_transverse (K : Kind) (j : Fin k) (f : SchwartzMap (Coord k) F)
    (v : Coord k) (hv : v j = 0) (u : ℂ) (x : Coord k) :
    fderiv ℝ (integrand K j f u) x v = integrand K j (SchwartzMap.pderivCLM ℂ v f) u x := by
  let L := argument j u
  have hL : L v = 0 := by simp [L,hv]
  have hs : ContDiff ℝ ∞ circle := Complex.contDiff_exp.comp (ofRealCLM.contDiff.mul contDiff_const)
  have hφ := ((hs.differentiable (by simp) (L x)).hasFDerivAt.comp x L.hasFDerivAt)
  have hg := f.differentiableAt.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const (Pi.single j u))
  have h := (hφ.smul hg).const_smul (amplitude K u)
  change fderiv ℝ (fun y => amplitude K u • (circle (L y) • f (y-Pi.single j u))) x v = _
  simp only [Function.comp_apply,id_eq] at h
  rw [h.fderiv]
  simp [integrand,twisted,ContinuousLinearMap.smulRight_apply,hL,L,phase,Function.comp_def,hv]

variable [CompleteSpace F]

theorem commute_direction (K : Kind) (j : Fin k) (v : Coord k) (hv : v j=0) (f : SchwartzMap (Coord k) F) :
    SchwartzMap.pderivCLM ℂ v (coordinateCLM K j f) = coordinateCLM K j (SchwartzMap.pderivCLM ℂ v f) := by
  ext x
  change fderiv ℝ (average K j f) x v = average K j (SchwartzMap.pderivCLM ℂ v f) x
  have h := (taylor_average K j f).eq_iteratedFDeriv (m := 1) (by simp) x
  have h' := congrArg (fun T : Coord k [×1]→L[ℝ] F => T (fun _ => v)) h.symm
  dsimp only at h'
  rw [ContinuousMultilinearMap.integral_apply (integrable_deriv K j f 1 x)] at h'
  simp only [iteratedFDeriv_one_apply] at h'
  rw [h']
  apply integral_congr_ae
  exact .of_forall (fun u => integrand_transverse K j f v hv u x)

omit [CompleteSpace F] in
/-- Coordinate multiplication acts continuously on the entire Schwartz space. -/
def multiplyCoordinate (j : Fin k) : SchwartzMap (Coord k) F →L[ℂ] SchwartzMap (Coord k) F :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] F →L[ℂ] F).flip
    (ContinuousLinearMap.proj j : Coord k →L[ℝ] ℂ).hasTemperateGrowth

theorem commute_multiplication (K : Kind) {j l : Fin k} (hl : l ≠ j) (f : SchwartzMap (Coord k) F) :
    multiplyCoordinate l (coordinateCLM K j f) = coordinateCLM K j (multiplyCoordinate l f) := by
  ext x
  change x l • coordinateCLM K j f x = coordinateCLM K j (multiplyCoordinate l f) x
  rw [coordinateCLM_apply,coordinateCLM_apply,← integral_smul]
  apply integral_congr_ae
  filter_upwards with w
  change x l • K.kernel (x j) w • f (Function.update x j w) =
    K.kernel (x j) w • Function.update x j w l • f (Function.update x j w)
  rw [Function.update_of_ne hl,smul_comm]

omit [CompleteSpace F] in
/-- Half-density conjugation gives the Wirtinger derivative plus z_j/2. -/
def gaussianDerivative (j : Fin k) : SchwartzMap (Coord k) F →L[ℂ] SchwartzMap (Coord k) F :=
  (2:ℂ)⁻¹ • (SchwartzMap.pderivCLM ℂ (Pi.single j 1) +
    I • SchwartzMap.pderivCLM ℂ (Pi.single j I) + multiplyCoordinate j)

omit [CompleteSpace F] in
@[simp] theorem gaussianDerivative_apply (j : Fin k) (f : SchwartzMap (Coord k) F) (x : Coord k) :
    gaussianDerivative j f x = (2:ℂ)⁻¹ • (fderiv ℝ f x (Pi.single j 1) +
      I • fderiv ℝ f x (Pi.single j I) + x j • f x) := rfl

theorem commute_gaussianDerivative (K : Kind) {j l : Fin k} (hl : l ≠ j) (f : SchwartzMap (Coord k) F) :
    gaussianDerivative l (coordinateCLM K j f) = coordinateCLM K j (gaussianDerivative l f) := by
  simp only [gaussianDerivative,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,map_smul,map_add]
  rw [commute_direction K j _ (Pi.single_eq_of_ne hl.symm _),commute_direction K j _ (Pi.single_eq_of_ne hl.symm _),
    commute_multiplication K hl]

end AD470.SchwartzKernel
