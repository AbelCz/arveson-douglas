import AD470.AxisProduct
import AD470.WienerConvolution

noncomputable section
namespace AD470
open WienerConvolution

theorem inside_norm_sum (R : ℝ) (z : ℂ) (h : ‖z‖ < R) :
    HasSum (fun i : ℤ => ‖insideCoeff (R : ℂ) z i‖) (R - ‖z‖)⁻¹ := by
  let f := fun i : ℤ => ‖insideCoeff (R : ℂ) z i‖
  have inj : Function.Injective Int.negSucc := by intro x y h; injection h
  have supp (x : ℤ) (hx : x ∉ Set.range Int.negSucc) : f x = 0 := by
    cases x with
    | ofNat n => simp [f, insideCoeff]
    | negSucc n => exact (hx ⟨n, rfl⟩).elim
  apply (inj.hasSum_iff supp).mp
  convert inside_mass R z h using 1
  ext n
  dsimp only [Function.comp_apply, f]
  rw [insideCoeff, if_pos (by omega : Int.negSucc n < 0)]
  congr 3
  omega

theorem outside_norm_sum (R : ℝ) (z : ℂ) (hR : 0 < R) (h : R < ‖z‖) :
    HasSum (fun i : ℤ => ‖outsideCoeff (R : ℂ) z i‖) (‖z‖ - R)⁻¹ := by
  let f := fun i : ℤ => ‖outsideCoeff (R : ℂ) z i‖
  have inj : Function.Injective Int.ofNat := by intro x y h; injection h
  have supp (x : ℤ) (hx : x ∉ Set.range Int.ofNat) : f x = 0 := by
    cases x with
    | ofNat n => exact (hx ⟨n, rfl⟩).elim
    | negSucc n => simp [f, outsideCoeff]
  apply (inj.hasSum_iff supp).mp
  simpa [Function.comp_def, f, outsideCoeff] using outside_mass R z hR h

def linearSymbol (R : ℝ) (z : ℂ) : ℤ → ℂ :=
  polynomial (m := 1) ![-z,(R : ℂ)]

/-- Exact inverse of Ru-z in the concrete bilateral coefficient algebra,
with its ℓ¹ norm. -/
theorem linear_axis_inverse (R : ℝ) (z : ℂ) (hR : 0 < R) (h : R ≠ ‖z‖) :
    ∃ a : Coefficients ℤ, normOne a.coeff = |R - ‖z‖|⁻¹ ∧
      ∀ n : ℤ, convolution (linearSymbol R z) a.coeff n = if n = 0 then 1 else 0 := by
  have conv (a : ℤ → ℂ) (n : ℤ) :
      convolution (linearSymbol R z) a n = R * a (n-1) - z * a n := by
    rw [linearSymbol, polynomial_convolution, Fin.sum_univ_two]
    simp [sub_eq_add_neg, add_comm]
  rcases lt_or_gt_of_ne h with hout | hin
  · have hs := outside_norm_sum R z hR hout
    refine ⟨⟨outsideCoeff R z, hs.summable⟩, ?_, ?_⟩
    · simpa [normOne, abs_of_neg (sub_neg.mpr hout), neg_sub] using hs.tsum_eq
    · intro n
      rw [conv]
      exact outside_recurrence R z (norm_pos_iff.mp (hR.trans hout)) n
  · have hs := inside_norm_sum R z hin
    refine ⟨⟨insideCoeff R z, hs.summable⟩, ?_, ?_⟩
    · simpa [normOne, abs_of_pos (sub_pos.mpr hin)] using hs.tsum_eq
    · intro n
      rw [conv]
      exact inside_recurrence R z (Complex.ofReal_ne_zero.mpr hR.ne') n

#print axioms linear_axis_inverse
end AD470
