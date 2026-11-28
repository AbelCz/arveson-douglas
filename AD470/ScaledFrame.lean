import AD470.SelectedResidual
import AD470.LocalKernel

noncomputable section
open scoped BigOperators Matrix
namespace AD470.LocalKernel

/-- A single polynomial frame in the selected chart. Its coefficient operator
takes original, unscaled kernel sections and represents their pullbacks at r. -/
structure ScaledFrame {k b s : ℕ} (A : Matrix (Fin b) (Fin s) (Poly (k+1)))
    (L N : ℕ) (C ρ : ℝ) (r : Radius) where
  center : Fin (k+1) → ℂ
  chart : NodeChart.Chart center
  R : ℝ
  circle : 1/3 ≤ R
  fit : ChartPullback.Fits R ρ
  n : ℕ
  count : n ≤ N
  frame : Matrix (Fin s) (Fin n) (Poly (k+1))
  kernel : A.map (SelectedResidual.scaledPolynomial chart R ρ) * frame = 0
  degree : ∀ i a, (frame i a).totalDegree ≤ L
  columnBound : ∀ a, polynomialColumnSize (fun i => frame i a) ≤ C
  coordinates : Inputs A →ₗ[ℂ] (Fin n → Taylor (k+1))
  cost : ∀ H, vectorSize (coordinates H) ≤ C * vectorSize H.val
  represents : ∀ H, (frame.map ((restrictHom _ r).comp (PowerSeriesWiener.ofPolynomial _))).mulVec
    (coordinates H) = restriction r ∘ ChartPullback.pull chart fit ∘ H.val

end AD470.LocalKernel
