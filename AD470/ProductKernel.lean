import AD470.FrozenLineKernel
import Mathlib.MeasureTheory.Integral.Pi

/-! Integration of the actual coordinate-line kernel against every transverse
coordinate, with a common bound in the same moving jet norm. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace AD470.ProductKernel
open GaussianKernelBounds FixedComplex FrozenTransport
abbrev Coord (k : ℕ) := Fin k → ℂ

local instance : SigmaFinite area := by
  apply Measure.sigmaFinite_of_le (volume : Measure ℂ)
  intro s
  change ENNReal.ofReal (Real.pi⁻¹) * volume s ≤ volume s
  apply mul_le_of_le_one_left' 
  exact ENNReal.ofReal_le_one.mpr ((inv_le_one₀ Real.pi_pos).mpr (by linarith [Real.two_le_pi]))

def flat (k : ℕ) : Measure (Coord k) := Measure.pi fun _ => area
local instance (k : ℕ) : SigmaFinite (flat k) := by unfold flat; infer_instance

def insert {k : ℕ} (j : Fin (k+1)) (z : ℂ) (y : Coord k) : Coord (k+1) :=
  j.insertNth (α := fun _ => ℂ) z y

theorem measurable_insert {k : ℕ} (j : Fin (k+1)) :
    Measurable (fun p : ℂ × Coord k => insert j p.1 p.2) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℂ) j).symm.measurable

theorem slice_integral {k : ℕ} (j : Fin (k+1)) (g : Coord (k+1) → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x, g x ∂flat (k+1)) = ∫⁻ y, ∫⁻ z, g (insert j z y) ∂area ∂flat k := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℂ) j
  have h : MeasurePreserving e (flat (k+1)) (area.prod (flat k)) :=
    measurePreserving_piFinSuccAbove (fun _ => area) j
  rw [← (MeasurePreserving.symm e h).lintegral_comp_emb e.symm.measurableEmbedding g]
  exact lintegral_prod_symm' _ (hg.comp e.symm.measurable)

def length {k : ℕ} (I : Ideal (Poly k)) (L n : ℕ) (x : Coord k) (v : Fin (sequence I L n).source → ℂ) :=
  Real.sqrt (movingSq I L x n v)

def energy {k : ℕ} (I : Ideal (Poly k)) (L n : ℕ) (f : Coord k → Fin (sequence I L n).source → ℂ)
    (x : Coord k) : ℝ≥0∞ := ENNReal.ofReal (length I L n x (f x)) ^ 2

theorem measurable_length {k : ℕ} (I : Ideal (Poly k)) (L n : ℕ) :
    Measurable (fun p : Coord k × (Fin (sequence I L n).source → ℂ) => length I L n p.1 p.2) :=
  (Real.continuous_sqrt.comp (MovingContinuity.movingSq_continuous I L n)).measurable

theorem measurable_energy {k : ℕ} (I : Ideal (Poly k)) (L n : ℕ) (f : Coord k → Fin (sequence I L n).source → ℂ)
    (hf : Measurable f) : Measurable (energy I L n f) :=
  (((measurable_length I L n).comp (measurable_id.prodMk hf)).ennreal_ofReal).pow_const 2

def operator {k s : ℕ} (K : Kind) (j : Fin k) (f : Coord k → Fin s → ℂ) (x : Coord k) : Fin s → ℂ :=
  ∫ w, K.kernel (x j) w • f (Function.update x j w) ∂area

theorem measurable_operator {k s : ℕ} (K : Kind) (j : Fin k) (f : Coord k → Fin s → ℂ)
    (hf : Measurable f) : Measurable (operator K j f) := by
  have hkeys : Measurable (fun p : Coord k × ℂ => (p.1 j,p.2)) :=
    ((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd
  have h : Measurable (fun p : Coord k × ℂ => K.kernel (p.1 j) p.2 • f (Function.update p.1 j p.2)) :=
    (K.measurable_kernel.comp hkeys).smul (hf.comp (measurable_update' (a := j)))
  exact h.stronglyMeasurable.integral_prod_right.measurable

theorem operator_insert {k s : ℕ} (K : Kind) (j : Fin (k+1)) (f : Coord (k+1) → Fin s → ℂ)
    (z : ℂ) (y : Coord k) :
    operator K j f (insert j z y) = ∫ w, K.kernel z w • f (insert j w y) ∂area := by
  simp only [operator,insert,Fin.insertNth_apply_same,Fin.update_insertNth]

def base {k : ℕ} (j : Fin (k+1)) (y : Coord k) : EuclideanSpace ℂ (Fin (k+1)) :=
  (WithLp.equiv 2 _).symm (insert j 0 y)

theorem line_eq {k : ℕ} (j : Fin (k+1)) (y : Coord k) (z : ℂ) :
    (fun i => FrozenLineKernel.line (base j y) j z i) = insert j z y := by
  funext i
  refine j.succAboveCases ?_ (fun l => ?_) i
  · simp [FrozenLineKernel.line,base,insert,EuclideanSpace.single_apply]
  · simp [FrozenLineKernel.line,base,insert,EuclideanSpace.single_apply,Fin.succAbove_ne]

theorem line_length {k : ℕ} (I : Ideal (Poly (k+1))) (L n : ℕ) (j : Fin (k+1)) (y : Coord k)
    (z : ℂ) (v : Fin (sequence I L n).source → ℂ) :
    GaussianTwist.fiber I L n (FrozenLineKernel.line (base j y) j z) v = length I L n (insert j z y) v := by
  unfold GaussianTwist.fiber length
  rw [line_eq]

theorem length_memLp {X : Type*} [MeasurableSpace X] (μ : Measure X) (g : X → ℝ)
    (hg : Measurable g) (hp : ∀ x, 0 ≤ g x)
    (hf : (∫⁻ x, ENNReal.ofReal (g x)^2 ∂μ) < ⊤) : MemLp g 2 μ := by
  refine ⟨hg.aestronglyMeasurable,(eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    (by norm_num) (by norm_num)).mpr ?_⟩
  simpa only [ENNReal.toReal_ofNat,ENNReal.rpow_two,← ofReal_norm_eq_enorm,Real.norm_of_nonneg (hp _)] using hf

/-- Tonelli with a uniform estimate on almost every finite-energy slice. -/
theorem assemble_slices {k : ℕ} (j : Fin (k+1)) (p q : Coord (k+1) → ℝ≥0∞)
    (hp : Measurable p) (hq : Measurable q) (B : ℝ≥0∞) (hin : (∫⁻ x, p x ∂flat (k+1)) < ⊤)
    (h : ∀ y, (∫⁻ z, p (insert j z y) ∂area) < ⊤ →
      (∫⁻ z, q (insert j z y) ∂area) ≤ B * ∫⁻ z, p (insert j z y) ∂area) :
    (∫⁻ x, q x ∂flat (k+1)) ≤ B * ∫⁻ x, p x ∂flat (k+1) := by
  rw [slice_integral j _ hp] at hin
  have hm : Measurable (fun y => ∫⁻ z, p (insert j z y) ∂area) :=
    (hp.comp (measurable_insert j)).lintegral_prod_left'
  rw [slice_integral j _ hq,slice_integral j _ hp,← lintegral_const_mul _ hm]
  exact lintegral_mono_ae ((ae_lt_top hm hin.ne).mono h)

end AD470.ProductKernel
