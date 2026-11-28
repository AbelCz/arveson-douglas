import AD470.ScaledFrame
import AD470.ReturnChart

/-! Transport the full scaled local frame back to the original positive Taylor
coordinates. The output constants and radius depend only on the input bounds. -/

noncomputable section
open scoped BigOperators Matrix
namespace AD470.LocalKernel

open ReturnChart
open WienerMatrix (size_nonneg)

/-- One bound for both the returned columns and the linear coefficient map. -/
def unscaleBound (ρ : ℝ) (L : ℕ) (C : ℝ) : ℝ :=
  max C ((max 1 (2 / lowerScale ρ))^L * C)

theorem unscaleBound_nonneg (ρ : ℝ) (L : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ unscaleBound ρ L C := hC.trans (le_max_left ..)

/-- The inverse substitution preserves the degree and number of kernel columns.
The same linear return acts on the coefficient vector for every original input. -/
theorem ScaledFrame.unscale {k b s L N : ℕ} {C ρ : ℝ} {r : Radius}
    {A : Matrix (Fin b) (Fin s) (Poly (k+1))}
    (F : ScaledFrame A L N C ρ r) (hρ : 0 < ρ) :
    HasFrame A L N (unscaleBound ρ L C) (outputRadius hρ r) := by
  let U : (Fin F.n → Taylor (k+1)) →ₗ[ℂ] (Fin F.n → Taylor (k+1)) :=
    LinearMap.pi fun a => (returnLinear F.chart F.circle hρ).comp (LinearMap.proj a)
  refine ⟨F.n, F.count, F.frame.map (inversePoly F.chart F.R ρ),
    return_kernel F.chart F.circle hρ A F.frame F.kernel, ?_, ?_, U.comp F.coordinates, ?_⟩
  · intro i a
    exact (inverse_degree F.chart F.R ρ (F.frame i a)).trans (F.degree i a)
  · intro a
    have hf := inverse_columnSize F.chart F.circle hρ (fun i => F.frame i a) (fun i => F.degree i a)
    have hpow : 0 ≤ (max 1 (2 / lowerScale ρ))^L :=
      pow_nonneg (zero_le_one.trans (le_max_left ..)) _
    exact hf.trans ((mul_le_mul_of_nonneg_left (F.columnBound a) hpow).trans (le_max_right ..))
  · intro H
    obtain ⟨he, hn⟩ := return_representation F.chart F.fit F.circle hρ r F.frame
      (F.coordinates H) H.val (F.represents H)
    exact ⟨hn.trans ((F.cost H).trans (mul_le_mul_of_nonneg_right (le_max_left ..)
      (Finset.sum_nonneg fun i _ => size_nonneg (H.val i)))), he⟩

end AD470.LocalKernel
