import AD470.SelectedCylinder
import AD470.PolynomialSymbol
import Mathlib.Algebra.MvPolynomial.Funext

noncomputable section
open scoped BigOperators Matrix
namespace AD470.SelectedSymbols
open NodeChart ChartSubstitution SimplexSampling KernelMinor SelectedCylinder
open CylinderInverse PolynomialSymbol WienerRing WienerConvolution WienerNeumann

private theorem linear_cancel {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) (hm : M*N=1)
    (p : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.aeval (linearCoordinates N) (MvPolynomial.aeval (linearCoordinates M) p) = p := by
  apply MvPolynomial.funext
  intro x
  rw [linear_chart_eval,linear_chart_eval,Matrix.mulVec_mulVec,hm,Matrix.one_mulVec]

/-- The actual chart chosen during sampling is invertible on the polynomial ring. -/
def chartEquiv {k : ℕ} {z : Fin (k+1) → ℂ} (c : Chart z) : Poly k ≃+* Poly k where
  toFun := MvPolynomial.aeval (linearCoordinates c.forward)
  invFun := MvPolynomial.aeval (linearCoordinates c.inverse)
  left_inv := linear_cancel c.forward c.inverse c.forward_inverse
  right_inv := linear_cancel c.inverse c.forward c.inverse_forward
  map_mul' := map_mul _
  map_add' := map_add _

def chartSymbol {k : ℕ} {z : Fin (k+1) → ℂ} (c : Chart z) (R ρ : ℝ) :
    Poly k →+* W (MixedIndex k) := (symbolHom R ρ).comp (chartEquiv c).toRingHom

/-- The scalar polynomial inverted on the cylinder is the determinant of the
    row-restricted frame after sending its entries into the Wiener algebra. -/
theorem mapped_minor {k j s h : ℕ} (β : Grid (k+1) j) (P : Matrix (Fin s) (Fin h) (Poly k))
    (S : SamplingMinor.RowSet s h) (R ρ : ℝ) :
    symbolHom R ρ (chartedMinor β P S) =
      ((P.map (chartSymbol (chooseChart (node (spacing j) β)) R ρ)).submatrix
        (SamplingMinor.rows S) id).det := by
  exact (chartSymbol (chooseChart (node (spacing j) β)) R ρ).map_det
    (P.submatrix (SamplingMinor.rows S) id)

/-- Uniform, bounded unit for a coordinate minor of the actual matrix of
    mapped polynomial kernel columns, including matrices with special-fiber rank drops. -/
theorem uniform_frame_unit (k b s h m : ℕ) :
    let j := (k+1)*s^2*m
    let g := (h+1)*j
    ∃ ρ η K : ℝ, 0 < ρ ∧ ρ ≤ 1/2 ∧ 0 < η ∧
      ∀ A : Matrix (Fin b) (Fin s) (Poly k), (∀ i a, (A i a).totalDegree ≤ m) →
      (A.map (algebraMap _ (FractionRing (Poly k)))).rank + (h+1) = s →
      ∃ (β : Grid (k+1) j) (P : Matrix (Fin s) (Fin (h+1)) (Poly k))
        (S : SamplingMinor.RowSet s (h+1)) (hP : ∀ i a, P i a ∈ Polys (k+1) j),
        A*P = 0 ∧ (∀ a, (∑ i, factorialNormSq ⟨P i a,hP i a⟩) = 1) ∧
        η ≤ ‖MvPolynomial.eval (node (spacing j) β) (minor P S)‖ ∧
        ∃ l < g+1, ∃ u : W (MixedIndex k),
          u * ((P.map (chartSymbol (chooseChart (node (spacing j) β)) (radius g l) ρ)).submatrix
            (SamplingMinor.rows S) id).det = 1 ∧ normOne (WienerRing.coeff u) ≤ K := by
  dsimp only
  obtain ⟨ρ,η,K,hr,hr',hη,hs⟩ := uniform_selected_inverse k b s h m
  refine ⟨ρ,η,K,hr,hr',hη,?_⟩
  intro A hA hrank
  obtain ⟨β,P,S,hP,hker,hunit,hdet,l,hl,v,hv,_,hi,hnorm⟩ := hs A hA hrank
  refine ⟨β,P,S,hP,hker,hunit,hdet,l,hl,pack v hv,?_,hnorm⟩
  rw [← mapped_minor]
  exact unit_of_cylinder _ _ _ hv hi

end AD470.SelectedSymbols
