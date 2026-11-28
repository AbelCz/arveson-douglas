import AD470.CoordinateL2
import AD470.DolbeaultMollify

/-! Almost-everywhere representative independence and linearity for the actual
Bochner slice integrals, including their exceptional slices. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace AD470.CoordinateAE
open ProductKernel GaussianKernelBounds FixedComplex
attribute [local instance] DolbeaultMollify.flatHaar
local instance : SigmaFinite area := by
  apply Measure.sigmaFinite_of_le (volume : Measure ℂ)
  intro s
  change ENNReal.ofReal (Real.pi⁻¹) * volume s ≤ volume s
  exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr ((inv_le_one₀ Real.pi_pos).mpr (by linarith [Real.two_le_pi])))

theorem ae_slice_iff {k : ℕ} (j : Fin (k+1)) {P : Coord (k+1) → Prop}
    (hP : MeasurableSet {x | P x}) :
    (∀ᵐ x ∂flat (k+1), P x) ↔ ∀ᵐ y ∂flat k, ∀ᵐ z ∂area, P (insert j z y) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℂ) j
  have h : MeasurePreserving e (flat (k+1)) (area.prod (flat k)) :=
    measurePreserving_piFinSuccAbove (fun _ => area) j
  have hs : MeasurableSet {p : ℂ × Coord k | P (insert j p.1 p.2)} :=
    (measurable_insert j) hP
  calc
    _ ↔ ∀ᵐ p ∂area.prod (flat k), P (e.symm p) := by
      conv_lhs => rw [← (MeasurePreserving.symm e h).map_eq]
      exact e.symm.measurableEmbedding.ae_map_iff
    _ ↔ ∀ᵐ z ∂area, ∀ᵐ y ∂flat k, P (insert j z y) := Measure.ae_prod_iff_ae_ae hs
    _ ↔ _ := Measure.ae_ae_comm hs

theorem operator_congr {k s : ℕ} (j : Fin (k+1)) (K : Kind)
    {f g : Coord (k+1) → Fin s → ℂ} (hf : Measurable f) (hg : Measurable g)
    (he : f =ᵐ[flat (k+1)] g) : operator K j f =ᵐ[flat (k+1)] operator K j g := by
  apply (ae_slice_iff j (measurableSet_eq_fun (measurable_operator K j f hf)
    (measurable_operator K j g hg))).2
  filter_upwards [(ae_slice_iff j (measurableSet_eq_fun hf hg)).1 he] with y hy
  exact Filter.Eventually.of_forall fun z => by
    rw [operator_insert,operator_insert]
    exact integral_congr_ae (hy.mono fun w hw => by simp only [hw])

theorem ae_integrable {k : ℕ} (I : Ideal (Poly (k+1))) (L n : ℕ) (j : Fin (k+1))
    (K : Kind) (f : Coord (k+1) → Fin (sequence I L n).source → ℂ) (hf : Measurable f)
    (hfin : (∫⁻ x, energy I L n f x ∂flat (k+1)) < ⊤) :
    ∀ᵐ x ∂flat (k+1), Integrable (fun w => K.kernel (x j) w • f (Function.update x j w)) area := by
  have hkeys : Measurable (fun p : Coord (k+1) × ℂ => (p.1 j,p.2)) :=
    ((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd
  have hm : Measurable (fun p : Coord (k+1) × ℂ =>
      K.kernel (p.1 j) p.2 • f (Function.update p.1 j p.2)) :=
    (K.measurable_kernel.comp hkeys).smul
      (hf.comp (measurable_update' (a := j)))
  let P (x : Coord (k+1)) := Integrable (fun w => K.kernel (x j) w • f (Function.update x j w)) area
  have hP : MeasurableSet {x | P x} := measurableSet_integrable (ν := area)
    (f := fun x w => K.kernel (x j) w • f (Function.update x j w)) hm.stronglyMeasurable
  apply (ae_slice_iff j hP).2
  have hE := measurable_energy I L n f hf
  rw [slice_integral j _ hE] at hfin
  have ht := ae_lt_top (hE.comp (measurable_insert j)).lintegral_prod_left' hfin.ne
  filter_upwards [ht] with y hy
  change ∀ᵐ z ∂area, Integrable (fun w => K.kernel ((insert j z y) j) w • f (Function.update (insert j z y) j w)) area
  simpa only [ProductKernel.insert, Fin.insertNth_apply_same, Fin.update_insertNth] using
    CoordinateL2.slice_integrable I L n j K f hf y hy

theorem operator_sub {k : ℕ} (I : Ideal (Poly (k+1))) (L n : ℕ) (j : Fin (k+1))
    (K : Kind) (f g : Coord (k+1) → Fin (sequence I L n).source → ℂ)
    (hf : Measurable f) (hg : Measurable g)
    (hef : (∫⁻ x, energy I L n f x ∂flat (k+1)) < ⊤)
    (heg : (∫⁻ x, energy I L n g x ∂flat (k+1)) < ⊤) :
    operator K j (f-g) =ᵐ[flat (k+1)] operator K j f - operator K j g := by
  filter_upwards [ae_integrable I L n j K f hf hef, ae_integrable I L n j K g hg heg] with x h₁ h₂
  simpa only [operator, Pi.sub_apply, smul_sub] using integral_sub h₁ h₂

end AD470.CoordinateAE
