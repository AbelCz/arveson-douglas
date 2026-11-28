import AD470.TransverseInduction
import AD470.UnscaleFrame

noncomputable section
namespace AD470.LocalKernel

/-- Uniform local polynomial kernel division on positive Wiener polydisks.
The bounds and output radius precede the matrix, and its finite frame and
bounded complex-linear coefficient operator precede every kernel section. -/
theorem uniform_polynomial_kernel (k m b s : ℕ) : UniformClaim k m b s := by
  induction k generalizing b s with
  | zero => exact uniform_zero_variables m b s
  | succ k ih =>
    apply FrameParameters.uniform_from_positive_nullities
    intro h
    obtain ⟨L,N,C,ρ,hC,hρ,r,hs⟩ := TransverseInduction.scaled_frame_step k m b s h.val ih
    refine ⟨L,N,unscaleBound ρ L C,unscaleBound_nonneg ρ L hC,ReturnChart.outputRadius hρ r,?_⟩
    intro A hA hrank
    obtain ⟨F⟩ := hs A hA hrank
    exact F.unscale hρ

#print axioms uniform_polynomial_kernel
end AD470.LocalKernel
