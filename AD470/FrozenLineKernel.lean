import AD470.InjectiveMovingKernel
import AD470.GaussianTwist
import AD470.MovingContinuity

/-! The normalized one-coordinate Gaussian operators on the actual moving
fibers. Each line constant is independent of its transverse coordinates. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace AD470.FrozenLineKernel
open FixedComplex FrozenTransport GaussianTwist GaussianKernelBounds
variable {k : ℕ}

def line (a : E k) (j : Fin k) (x : ℂ) : E k := a + x • EuclideanSpace.single j 1

theorem line_dist (a : E k) (j : Fin k) (z w : ℂ) : ‖line a j z - line a j w‖ = ‖z-w‖ := by
  simp [line,← sub_smul,norm_smul,EuclideanSpace.norm_single]

private def embedding (I : Ideal (Poly k)) (L n : ℕ) (a : E k) (j : Fin k) (z : ℂ) :=
  (FrozenIsometry.change I L (fun i => line a j z i) n).toLinearMap.toContinuousLinearMap

private theorem length_eq (I : Ideal (Poly k)) (L n : ℕ) (a : E k) (j : Fin k) (z : ℂ) (v) :
    ‖embedding I L n a j z v‖ = fiber I L n (line a j z) v :=
  FrozenIsometry.change_norm .. 

theorem line_length_continuous (I : Ideal (Poly k)) (L n : ℕ) (a : E k) (j : Fin k) :
    Continuous (fun p : ℂ × (Fin (sequence I L n).source → ℂ) => fiber I L n (line a j p.1) p.2) := by
  have hc : Continuous (fun z => line a j z) := continuous_const.add (continuous_id.smul continuous_const)
  have hd : Continuous (fun z : ℂ => fun i => line a j z i) :=
    (PiLp.continuous_equiv 2 _).comp hc
  exact Real.continuous_sqrt.comp ((MovingContinuity.movingSq_continuous I L n).comp
    ((hd.comp continuous_fst).prodMk continuous_snd))

/-- One actual coordinate line with either kernel. The norm bounds contain
only the fixed ideal complex and its stage, and the scalar kernel mass. -/
theorem line_operator (I : Ideal (Poly k)) (L n : ℕ) (a : E k) (j : Fin k) (K : Kind)
    (f : ℂ → Fin (sequence I L n).source → ℂ) (hf : Measurable f)
    (h2 : MemLp (fun z => fiber I L n (line a j z) (f z)) 2 area) :
    let T (z : ℂ) := ∫ w, K.kernel z w • f w ∂area
    (∀ᵐ z ∂area, Integrable (fun w => K.kernel z w • f w) area) ∧
    MemLp (fun z => fiber I L n (line a j z) (T z)) 2 area ∧
    (∫⁻ z, ENNReal.ofReal (fiber I L n (line a j z) (T z)) ^2 ∂area) ≤
      (ENNReal.ofReal (growthConstant I L n) * ENNReal.ofReal (mass (growthDegree I L n) K.q))^2 *
      ∫⁻ w, ENNReal.ofReal (fiber I L n (line a j w) (f w)) ^2 ∂area := by
  let J := embedding I L n a j
  have hi z : Function.Injective (J z) := (FrozenIsometry.change I L _ n).injective
  have hn : Measurable (fun p : ℂ × (Fin (sequence I L n).source → ℂ) => ‖J p.1 p.2‖) := by
    simpa only [J,length_eq] using (line_length_continuous I L n a j).measurable
  have hcomp (z w : ℂ) (v) : ‖J z v‖ ≤ growthConstant I L n * (1+‖z-w‖)^growthDegree I L n * ‖J w v‖ := by
    simp only [J,length_eq,← line_dist a j z w]
    exact (compare_norm I L n (line a j z) (line a j w) v).1
  have hm : MemLp (fun w => ‖J w (f w)‖) 2 area := by simpa only [J,length_eq] using h2
  obtain ⟨hint,hout,hbound⟩ := InjectiveMovingKernel.moving_kernel K J hi hn _ _
    (growthConstant_nonneg I L n) hcomp f hf hm
  refine ⟨hint.mono (fun z h => h.1),?_,?_⟩
  · simpa only [J,length_eq] using hout
  · simpa only [← ofReal_norm_eq_enorm,J,length_eq] using hbound

end AD470.FrozenLineKernel
