import AD470.GlobalDescent
import AD470.HomogeneousMovingLift

/-! The normalization of physical Lebesgue measure in the weak solver and
the normalization of the polynomial Gaussian in the homogeneous projection. -/
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
namespace AD470.PhysicalGaussian
open ProductKernel GaussianKernelBounds FrozenTransport
variable {d : ℕ}

private instance : SigmaFinite area := by
  apply Measure.sigmaFinite_of_le (volume : Measure ℂ)
  intro s
  change ENNReal.ofReal (Real.pi⁻¹) * volume s ≤ volume s
  apply mul_le_of_le_one_left'
  exact ENNReal.ofReal_le_one.mpr ((inv_le_one₀ Real.pi_pos).mpr (by linarith [Real.two_le_pi]))

theorem flat_eq (d : ℕ) : flat d = (ENNReal.ofReal (Real.pi⁻¹))^d • volume := by
  apply Measure.pi_eq
  intro s _
  change (ENNReal.ofReal (Real.pi⁻¹))^d * (Measure.pi (fun _ : Fin d => (volume : Measure ℂ))) (Set.univ.pi s) =
    ∏ i, ENNReal.ofReal (Real.pi⁻¹) * volume (s i)
  rw [Measure.pi_pi,Finset.prod_mul_distrib]
  simp

def weight (x : Coord d) : ℝ≥0 := ⟨Real.exp (-(∑ i, ‖x i‖^2)),(Real.exp_pos _).le⟩

theorem measurable_weight (d : ℕ) : Measurable (@weight d) := by
  unfold weight
  fun_prop

theorem gaussian_eq (d : ℕ) : GaussianMoments.gaussian d =
    (flat d).withDensity (fun x => (weight x : ℝ≥0∞)) := by
  rw [flat_eq,withDensity_smul_measure,← withDensity_smul _ ((measurable_weight d).coe_nnreal_ennreal)]
  unfold GaussianMoments.gaussian
  congr 1
  funext x
  change (GaussianMoments.density x : ℝ≥0∞) = ENNReal.ofReal (Real.pi⁻¹)^d * (weight x : ℝ≥0∞)
  rw [← ENNReal.ofReal_coe_nnreal,GaussianMoments.density_formula,
    ← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp [weight,div_eq_mul_inv,mul_comm]

theorem weighted_sq (I : Ideal (Poly d)) (D n : ℕ) (f : Coord d → GraphCore.Coeff I D n) (x : Coord d) :
    weight x • movingSq I D x n (f x) = GraphCore.sq I D n f x := by
  change Real.exp (-(∑ i, ‖x i‖^2)) * _ = _
  rw [GraphCore.sq,GraphCore.size,mul_pow,ProductKernel.length,
    Real.sq_sqrt (show 0 ≤ movingSq I D x n (f x) from cost_nonneg I D x n _),GaussianTwist.half,← Real.exp_nat_mul,PiLp.norm_sq_eq_of_L2]
  congr 2
  change -(∑ i, ‖x i‖^2) = 2 * (-(∑ i, ‖x i‖^2)/2)
  ring

theorem component_energy (I : Ideal (Poly d)) (D n : ℕ) (u : MovingSolver.Fields I D n)
    (hf : SolverEnergy.Finite I D n u) (t : Fin d → Bool) :
    Integrable (fun x => movingSq I D x n (u t x)) (GaussianMoments.gaussian d) ∧
    (∫ x, movingSq I D x n (u t x) ∂GaussianMoments.gaussian d) ≤ (MovingSolver.norm I D n u)^2 := by
  rw [gaussian_eq,integrable_withDensity_iff_integrable_smul (measurable_weight d),
    integral_withDensity_eq_integral_smul (measurable_weight d)]
  simp only [weighted_sq]
  refine ⟨((SolverEnergy.finite_iff ..).mp hf).2 t,?_⟩
  rw [MovingSolver.norm,← ENNReal.toReal_rpow,← Real.sqrt_eq_rpow,Real.sq_sqrt ENNReal.toReal_nonneg,
    SolverEnergy.total_toReal _ _ _ _ hf]
  let g := fun b => ∫ x, GraphCore.sq I D n (u b) x ∂flat d
  exact Finset.single_le_sum (f := g) (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ t)

end AD470.PhysicalGaussian
