import AD470.PartitionAssembly
import AD470.CechLiftEnergy

noncomputable section
open MeasureTheory
namespace AD470.CechLift

/-- The full degree-independent two-slot estimate for the original ideals. -/
theorem uniform_division : degreeUniformDivisionTarget := by
  intro d _ I _ hI
  obtain ⟨T⟩ := tower_exists I
  obtain ⟨η,hη,hr⟩ := finite_scale T d
  have level (n : Fin (d+1)) := glued_energy T hη n.val (hr n.val (by omega))
  choose M hM using level
  let bound (n : ℕ) : ℝ := if h : n ≤ d then M ⟨n,by omega⟩ else 0
  apply GluedDivision.of_partition_forms I T.L bound hI
  intro F hf
  obtain ⟨G⟩ := family_exists T (LatticePartition.node η) d hr F hf
  apply partition_input G hη hr bound
  intro n hn
  simpa only [bound,dif_pos hn] using hM (⟨n,by omega⟩ : Fin (d+1)) G hn


/-- The same conclusion in the two independent normalized physical Gaussian
slots, with D and K chosen before the basis, grade and polynomial. -/
theorem uniform_gaussian_integral (d : ℕ) (hd : 0 < d) (I : Ideal (Poly d)) (hproper : I ≠ ⊤)
    (hI : ∀ f ∈ I, ∀ n, MvPolynomial.homogeneousComponent n f ∈ I) :
    ∃ (D : ℕ) (K : ℝ), 0 ≤ K ∧
      (∃ (s : ℕ) (p : Fin s → Poly d) (k : Fin s → ℕ), homogeneousCutoffBasis I D p k) ∧
      ∀ (s : ℕ) (p : Fin s → Poly d) (k : Fin s → ℕ), homogeneousCutoffBasis I D p k →
        ∀ (n : ℕ) (F : Poly d), F ∈ I → F.IsHomogeneous n → ∃ c : Fin s → Poly d,
          (∀ i, correctCoefficientGrade n (k i) (c i)) ∧ (∑ i, p i * c i) = F ∧
          (∫ zw : (Fin d → ℂ) × (Fin d → ℂ), Complex.normSq
            (∑ i, MvPolynomial.eval (zw.1+zw.2) (p i) * MvPolynomial.eval zw.1 (c i))
            ∂(GaussianMoments.gaussian d).prod (GaussianMoments.gaussian d)) ≤
            K * ∫ z, Complex.normSq (MvPolynomial.eval z F) ∂GaussianMoments.gaussian d := by
  obtain ⟨D,K,hK,hbasis,h⟩ := uniform_division d hd I hproper hI
  refine ⟨D,K,hK,hbasis,?_⟩
  intro s p k hp n F hi hf
  obtain ⟨c,hc,he,hbound⟩ := h s p k hp n F hi hf
  refine ⟨c,hc,he,?_⟩
  simpa only [GaussianMoments.jet_integral,GaussianMoments.fock_integral] using hbound

end AD470.CechLift
