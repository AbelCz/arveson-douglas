import AD470.FrozenTransport
import Mathlib.Topology.Algebra.MvPolynomial

/-! Joint continuity of the squared moving metric in the fixed
coordinates. The center-dependent orthonormal basis does not enter. -/
noncomputable section
open scoped BigOperators
namespace AD470.MovingContinuity
open MvPolynomial FixedComplex FrozenTransport
variable {k : ℕ}

theorem translate_coeff_eval (a : Fin k → ℂ) (α : Fin k →₀ ℕ) (p : Poly k) :
    (JetTransport.translate a p).coeff α = eval a ((shifted p).coeff α) := by
  have he : (map (eval a)).comp (shifted (d := k)) = (JetTransport.translate a).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [shifted,JetTransport.translate]
    · intro i
      simp [shifted,JetTransport.translate]
  rw [← show map (eval a) (shifted p) = JetTransport.translate a p from DFunLike.congr_fun he p,
    coeff_map]

theorem coefficient_continuous (P : Differential k) (α : Fin k →₀ ℕ) :
    Continuous (fun x : (Fin k → ℂ) × (Fin P.source → ℂ) => levelCoefficient P x.1 α x.2) := by
  apply continuous_pi
  intro i
  have he (x : (Fin k → ℂ) × (Fin P.source → ℂ)) :
      levelCoefficient P x.1 α x.2 i =
        ∑ l, x.2 l * eval x.1 ((shifted (P.matrix i l)).coeff α) := by
    change (JetTransport.translate x.1 (∑ l, x.2 l • P.matrix i l)).coeff α = _
    simp only [map_sum,map_smul,coeff_sum,coeff_smul,smul_eq_mul,translate_coeff_eval]
  simp_rw [he]
  exact continuous_finset_sum _ (fun l _ => ((continuous_apply l).comp continuous_snd).mul
    ((MvPolynomial.continuous_eval _).comp continuous_fst))

theorem movingSq_continuous (I : Ideal (Poly k)) (L n : ℕ) :
    Continuous (fun x : (Fin k → ℂ) × (Fin (sequence I L n).source → ℂ) => movingSq I L x.1 n x.2) := by
  induction n with
  | zero =>
    simp_rw [first_sum]
    exact continuous_finset_sum _ (fun α _ => continuous_const.mul
      (Complex.continuous_normSq.comp ((continuous_apply 0).comp (coefficient_continuous (first I L) α))))
  | succ n ih =>
    simp_rw [next_sum]
    exact continuous_finset_sum _ (fun α _ => continuous_const.mul
      (ih.comp (continuous_fst.prodMk (coefficient_continuous (sequence I L (n+1)) α))))

end AD470.MovingContinuity
