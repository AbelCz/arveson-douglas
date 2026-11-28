import AD470.WeakPolynomialMatrix
import AD470.ClosedSolver

/-! The polynomial differentials of the fixed complex act contractively
on the entire Gaussian spaces used in the descending correction. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace AD470.DescentEnergy
open FixedComplex FrozenTransport WeakPolynomialMatrix SolverEnergy MovingSolver
variable {d : ℕ} (I : Ideal (Poly d)) (L : ℕ)

abbrev P (n : ℕ) := (sequence I L n).matrix
abbrev down (n : ℕ) (f : MovingSolver.Fields I L (n+1)) : MovingSolver.Fields I L n :=
  act (P I L (n+1)) f

theorem chain (n : ℕ) (f : MovingSolver.Fields I L (n+1)) :
    act (P I L n) (down I L n f) = 0 := by
  funext t x
  change ((P I L n).map (MvPolynomial.eval x)).mulVec
    (((P I L (n+1)).map (MvPolynomial.eval x)).mulVec _) = 0
  rw [Matrix.mulVec_mulVec,← Matrix.map_mul,complex_identity,Matrix.map_zero _ (map_zero _),Matrix.zero_mulVec]

theorem down_total (n : ℕ) (f : MovingSolver.Fields I L (n+1)) :
    total I L n (down I L n f) ≤ total I L (n+1) f := by
  apply Finset.sum_le_sum
  intro t _
  apply lintegral_mono
  intro x
  apply pow_le_pow_left' _ 2
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact Real.sqrt_le_sqrt (differential_contractive I L n x (f t x))

theorem down_finite (n : ℕ) (f : MovingSolver.Fields I L (n+1)) (hf : Finite I L (n+1) f) :
    Finite I L n (down I L n f) :=
  ⟨measured _ _ hf.1, (down_total I L n f).trans_lt hf.2⟩

theorem down_norm (n : ℕ) (f : MovingSolver.Fields I L (n+1)) (hf : Finite I L (n+1) f) :
    MovingSolver.norm I L n (down I L n f) ≤ MovingSolver.norm I L (n+1) f := by
  apply ENNReal.toReal_mono
  · exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0:ℝ) < 1/2)).2 hf.2 |>.ne
  · exact ENNReal.rpow_le_rpow (down_total I L n f) (by norm_num)

private theorem weighted_neg_norm (n : ℕ) (g : MovingSolver.Fields I L n) :
    MovingHomotopyBound.norm I L n (-(MovingSolver.weight g)) =
    MovingHomotopyBound.norm I L n (MovingSolver.weight g) := by
  have hn (x : ProductKernel.Coord d) (v : GraphCore.Coeff I L n) :
      ProductKernel.length I L n x (-v) = ProductKernel.length I L n x v := by
    simp only [ProductKernel.length,← FrozenIsometry.change_norm,map_neg,norm_neg]
  simp only [MovingHomotopyBound.norm,MovingHomotopyBound.total,ProductKernel.energy,Pi.neg_apply,hn]

theorem norm_sub (n : ℕ) (f g : MovingSolver.Fields I L n)
    (hf : Finite I L n f) (hg : Finite I L n g) :
    MovingSolver.norm I L n (f-g) ≤ MovingSolver.norm I L n f + MovingSolver.norm I L n g := by
  let N := fun v : MovingSolver.Fields I L n => MovingHomotopyBound.norm I L n (weight v)
  have hN (v : MovingSolver.Fields I L n) : MovingSolver.norm I L n v = (N v).toReal := by
    rw [MovingSolver.norm,←total_weight]; rfl
  have hfin (v) (hv : Finite I L n v) : N v < ⊤ := by
    apply (MovingHomotopyBound.norm_lt_top_iff ..).2
    rw [total_weight]
    exact hv.2
  have hs : weight (f-g) = weight f + (-(weight g)) := by
    funext t x
    change DensityTransport.U x • (f t x - g t x) = _ + -_
    rw [smul_sub,sub_eq_add_neg]; rfl
  have h := MovingHomotopyBound.norm_add_le I L n (weight f) (-(weight g))
    (measurable_weight I L n f hf.1) (fun t => (measurable_weight I L n g hg.1 t).neg)
  rw [←hs,weighted_neg_norm] at h
  rw [hN,hN,hN,←ENNReal.toReal_add (hfin f hf).ne (hfin g hg).ne]
  exact ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hfin f hf,hfin g hg⟩).ne h

end AD470.DescentEnergy
