import AD470.HomogeneousProjection
import AD470.FrozenTransport

/-! The first frozen jet's moving Gaussian norm and transfer from its chosen
    coordinates to any homogeneous cutoff basis. -/

noncomputable section
open MeasureTheory Complex MvPolynomial
open scoped BigOperators Matrix
namespace AD470.HomogeneousMovingLift
open HomogeneousProjection GaussianMoments FixedComplex FrozenTransport

variable {d : ℕ}

abbrev firstPoly (I : Ideal (Poly d)) (D : ℕ) := (first I D).matrix 0

private theorem frozen_poly (I : Ideal (Poly d)) (D : ℕ) (z : Coord d) (v : Fin (first I D).source → ℂ) :
    (JetEmbedding.frozen I D z 0).T v = JetTransport.translate z ((combination (first I D) v) 0) := by
  change JetEmbedding.adjoin JetEmbedding.scalar.T z (combination (first I D) v) = _
  apply MvPolynomial.ext
  intro α
  rw [JetEmbedding.adjoin_coeff]
  rfl

theorem first_slice (I : Ideal (Poly d)) (D : ℕ) (c : Fin (first I D).source → Coord d → ℂ)
    (z : Coord d) :
    (∫ w, Complex.normSq (entireJet (firstPoly I D) c (z,w)) ∂gaussian d) =
      movingSq I D z 0 (fun i => c i z) := by
  let p := (JetEmbedding.frozen I D z 0).T (fun i => c i z)
  change _ = fockSq (p : Poly d)
  rw [← fock_integral]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro w
  apply congrArg Complex.normSq
  change _ = MvPolynomial.eval w ((JetEmbedding.frozen I D z 0).T _)
  rw [frozen_poly,JetTransport.eval_translate]
  simp only [entireJet,combination,LinearMap.coe_mk,AddHom.coe_mk, map_sum,
    MvPolynomial.smul_eq_C_mul,map_mul,MvPolynomial.eval_C,firstPoly]
  exact Finset.sum_congr rfl fun i _ => mul_comm .. 

theorem moving_integrable (I : Ideal (Poly d)) (D : ℕ) (c : Fin (first I D).source → Coord d → ℂ)
    (hc : ∀ i, Continuous (c i))
    (hm : Integrable (fun z => movingSq I D z 0 (fun i => c i z)) (gaussian d)) :
    Integrable (fun x => Complex.normSq (entireJet (firstPoly I D) c x)) (productGaussian d) := by
  apply (integrable_prod_iff ((Complex.continuous_normSq.comp (continuous_entireJet _ _ hc)).aestronglyMeasurable)).mpr
  constructor
  · apply Filter.Eventually.of_forall
    intro z
    let p := JetTransport.translate z ((combination (first I D) (fun i => c i z)) 0)
    have he (w : Coord d) : entireJet (firstPoly I D) c (z,w) = MvPolynomial.eval w p := by
      rw [show MvPolynomial.eval w p = _ from JetTransport.eval_translate z w _]
      simp only [entireJet,combination,LinearMap.coe_mk,AddHom.coe_mk,map_sum,
        MvPolynomial.smul_eq_C_mul,map_mul,MvPolynomial.eval_C,firstPoly]
      exact Finset.sum_congr rfl fun i _ => mul_comm .. 
    change Integrable (fun w => Complex.normSq (entireJet (firstPoly I D) c (z,w))) _
    simpa only [he] using integrable_polynomial_square p
  · change Integrable (fun z => ∫ w, ‖Complex.normSq (entireJet (firstPoly I D) c (z,w))‖ ∂gaussian d) _
    simpa only [Real.norm_of_nonneg (Complex.normSq_nonneg _),first_slice] using hm

theorem moving_energy (I : Ideal (Poly d)) (D : ℕ) (c : Fin (first I D).source → Coord d → ℂ)
    (hc : ∀ i, Continuous (c i))
    (hm : Integrable (fun z => movingSq I D z 0 (fun i => c i z)) (gaussian d)) :
    (∫ x, Complex.normSq (entireJet (firstPoly I D) c x) ∂productGaussian d) =
      ∫ z, movingSq I D z 0 (fun i => c i z) ∂gaussian d := by
  rw [integral_prod _ (moving_integrable I D c hc hm)]
  simp_rw [first_slice]

/-- An entire lift in the fixed first coordinates suffices for every homogeneous
    cutoff basis. The entire vector is assumed only in the moving L² norm. -/
theorem cutoff_polynomial_lift (I : Ideal (Poly d)) (D : ℕ) {s : ℕ} (p : Fin s → Poly d)
    (k : Fin s → ℕ) (hp : homogeneousCutoffBasis I D p k)
    (c : Fin (first I D).source → Coord d → ℂ) (hc : ∀ i, Differentiable ℂ (c i))
    (n : ℕ) (F : Poly d) (hF : F.IsHomogeneous n)
    (hsolve : ∀ z, entireJet (firstPoly I D) c (z,0) = MvPolynomial.eval z F)
    (hm : Integrable (fun z => movingSq I D z 0 (fun i => c i z)) (gaussian d))
    (B : ℝ) (hB : (∫ z, movingSq I D z 0 (fun i => c i z) ∂gaussian d) ≤ B * fockSq F) :
    ∃ h : Fin s → Poly d, (∀ i, correctCoefficientGrade n (k i) (h i)) ∧
      (∑ i, p i * h i) = F ∧ jointSq (jet p h) ≤ B * fockSq F := by
  classical
  have hspan (a : Fin (first I D).source) : ∃ m : Fin s → ℂ, ∑ i, m i • p i = firstPoly I D a :=
    (Submodule.mem_span_range_iff_exists_fun ℂ).mp ((hp.2.2 _).mpr ⟨first_mem I D a,(first I D).bounded 0 a⟩)
  choose M hM using hspan
  let b (i : Fin s) (z : Coord d) := ∑ a, M a i * c a z
  have hb (i : Fin s) : Differentiable ℂ (b i) :=
    Differentiable.sum (fun a _ => (differentiable_const (M a i)).mul (hc a))
  have hjet : entireJet p b = entireJet (firstPoly I D) c := by
    funext x
    simp only [entireJet,b,Finset.mul_sum,← hM,map_sum,Finset.sum_mul,MvPolynomial.smul_eq_C_mul,
      map_mul,MvPolynomial.eval_C]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    exact Finset.sum_congr rfl fun i _ => by ring
  apply polynomial_lift_of_entire p k hp.2.1 b hb n F hF (by simpa only [hjet] using hsolve)
    (by rw [hjet]; exact moving_integrable I D c (fun i => (hc i).continuous) hm) B
  rw [hjet,moving_energy I D c (fun i => (hc i).continuous) hm]
  exact hB

end AD470.HomogeneousMovingLift
