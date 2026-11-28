import AD470.PhysicalGaussian
import AD470.VacuumLift
import AD470.WeylRegularity
import AD470.HomogeneousCutoff

/-! Interface from actual partition forms, in their physical coordinates,
to the simultaneous two-slot polynomial division estimate. -/
noncomputable section
open MeasureTheory
namespace AD470.GluedDivision
open SolverEnergy MovingSolver FixedComplex ExteriorHomotopy FormRows DescentEnergy WeakPolynomialMatrix
open HomogeneousProjection HomogeneousMovingLift FrozenTransport VacuumLift GaussianMoments
variable {d : ℕ}

/-- Concrete obligations on the partition-weighted Čech forms for one input. -/
structure Input (I : Ideal (Poly d)) (L : ℕ) (M : ℕ → ℝ) (F : Poly d) where
  a : (n : ℕ) → MovingSolver.Fields I L n
  finite : ∀ n, n ≤ d → Finite I L n (a n)
  pure : ∀ n, n ≤ d → Pure (a n) n
  row : ∀ n, n < d → WeakD (a n) (down I L n (a (n+1)))
  bound : ∀ n, n ≤ d → MovingSolver.norm I L n (a n) ≤ M n * Real.sqrt (fockSq F)
  image : ∀ x, act (P I L 0) (a 0) (vacuum d) x 0 = MvPolynomial.eval x F

attribute [local instance] DolbeaultMollify.flatHaar

theorem of_partition_forms (I : Ideal (Poly d)) (L : ℕ) (M : ℕ → ℝ)
    (hI : ∀ f ∈ I, ∀ n, MvPolynomial.homogeneousComponent n f ∈ I)
    (make : ∀ F ∈ I, Nonempty (Input I L M F)) : gaussianDivision d I := by
  classical
  let B := GlobalDescent.cost I L M 0 d
  refine ⟨L,B^2,sq_nonneg _,HomogeneousCutoff.basis_exists I L hI,?_⟩
  intro s p k hp n F hi hF
  obtain ⟨A⟩ := make F hi
  obtain ⟨c,hc,_,hcD,himg,hbound⟩ := GlobalDescent.descend I L A.a M _ A.finite A.pure A.row A.bound
  let f := c (vacuum d)
  obtain ⟨g,hg,heq⟩ := Weyl.vector_representative f (form_local I L 0 c hc (vacuum d))
    (fun i j => weakPartial_vacuum c hcD i j)
  let b (i : Fin (first I L).source) (x : WeakDolbeault.Space d) := g x i
  have hb (i) : Differentiable ℂ (b i) := (differentiable_pi.mp hg) i
  have hcont : Continuous (fun x : WeakDolbeault.Space d => entireJet (firstPoly I L) b (x,0)) :=
    (continuous_entireJet _ _ fun i => (hb i).continuous).comp (continuous_id.prodMk continuous_const)
  have he : (fun x : WeakDolbeault.Space d => entireJet (firstPoly I L) b (x,0)) =ᵐ[ProductKernel.flat d]
      (fun x => MvPolynomial.eval x F) := by
    filter_upwards [heq] with x hx
    simp only [entireJet,add_zero,b]
    rw [hx]
    exact (congrFun (congrFun (congrFun himg (vacuum d)) x) 0).trans (A.image x)
  have hsolve := Measure.eq_of_ae_eq he hcont (regular F).continuous
  have hac : gaussian d ≪ ProductKernel.flat d := by
    rw [PhysicalGaussian.gaussian_eq]
    exact withDensity_absolutelyContinuous _ _
  have he' : (fun x => movingSq I L x 0 (g x)) =ᵐ[gaussian d]
      (fun x => movingSq I L x 0 (f x)) := by
    filter_upwards [hac.ae_le heq] with x hx
    rw [hx]
  obtain ⟨hfi,henergy⟩ := PhysicalGaussian.component_energy I L 0 c hc (vacuum d)
  apply cutoff_polynomial_lift I L p k hp b hb n F hF (congrFun hsolve) (hfi.congr he'.symm) (B^2)
  change (∫ x, movingSq I L x 0 (g x) ∂gaussian d) ≤ _
  rw [integral_congr_ae he']
  have hsq := pow_le_pow_left₀ (show 0 ≤ MovingSolver.norm I L 0 c from ENNReal.toReal_nonneg) hbound 2
  rw [mul_pow,Real.sq_sqrt (fockSq_nonneg F)] at hsq
  exact henergy.trans hsq

end AD470.GluedDivision
