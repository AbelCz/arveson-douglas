import AD470.MovingSolver
import AD470.FormClosure

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace AD470.SolverEnergy
open MovingSolver GraphCore
variable {d : ℕ} (I : Ideal (Poly d)) (L r : ℕ)

def Finite (f : Fields I L r) := (∀ t, Measurable (f t)) ∧ total I L r f < ⊤

def EnergyConverges (u : ℕ → Fields I L r) (v : Fields I L r) :=
  ∀ t, Tendsto (fun m => ∫ x, GraphCore.sq I L r (fun x => u m t x - v t x) x ∂ProductKernel.flat d)
    atTop (𝓝 0)

theorem total_eq (f : Fields I L r) : total I L r f =
    ∑ t, ∫⁻ x, ENNReal.ofReal (GraphCore.sq I L r (f t) x) ∂ProductKernel.flat d := by
  simp only [total,GraphCore.sq,ENNReal.ofReal_pow (size_nonneg ..)]

theorem measurable_sq (f : WeakDolbeault.Space d → Coeff I L r) (hf : Measurable f) :
    Measurable (GraphCore.sq I L r f) :=
  ((size_continuous I L r).measurable.comp (measurable_id.prodMk hf)).pow_const 2

theorem finite_iff (f : Fields I L r) : Finite I L r f ↔ (∀ t, Measurable (f t)) ∧
    ∀ t, Integrable (GraphCore.sq I L r (f t)) (ProductKernel.flat d) := by
  rw [Finite,total_eq]
  constructor
  · rintro ⟨hm,h⟩
    exact ⟨hm, fun t => ⟨(measurable_sq I L r _ (hm t)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun _ => sq_nonneg _))).2
      ((ENNReal.sum_lt_top.mp h) t (Finset.mem_univ _))⟩⟩
  · rintro ⟨hm,hi⟩
    exact ⟨hm, ENNReal.sum_lt_top.mpr fun t _ =>
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun _ => sq_nonneg _))).1 (hi t).2⟩

theorem total_toReal (f : Fields I L r) (hf : Finite I L r f) : (total I L r f).toReal =
    ∑ t, ∫ x, GraphCore.sq I L r (f t) x ∂ProductKernel.flat d := by
  have h := hf.2
  rw [total_eq] at h ⊢
  rw [ENNReal.toReal_sum (fun t ht => (ENNReal.sum_lt_top.mp h t ht).ne)]
  exact Finset.sum_congr rfl fun t _ => (integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (fun _ => sq_nonneg _)) (measurable_sq I L r _ (hf.1 t)).aestronglyMeasurable).symm

theorem finite_zero : Finite I L r 0 := by
  refine ⟨fun _ => measurable_const,?_⟩
  rw [← total_weight]
  have hw : weight (0 : Fields I L r) = 0 := by funext t x; simp [weight]
  rw [hw,MovingHomotopyBound.total_zero]
  exact ENNReal.zero_lt_top

theorem finite_sub (f g : Fields I L r) (hf : Finite I L r f) (hg : Finite I L r g) :
    Finite I L r (f-g) := by
  apply (finite_iff ..).2
  refine ⟨fun t => (hf.1 t).sub (hg.1 t),fun t => ?_⟩
  have hi := (((finite_iff ..).1 hf).2 t).add (((finite_iff ..).1 hg).2 t)
  apply (hi.const_mul 2).mono' (measurable_sq I L r _ ((hf.1 t).sub (hg.1 t))).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  have hs : size I L r x (f t x - g t x) ≤ size I L r x (f t x) + size I L r x (g t x) := by
    simp only [size,ProductKernel.length,← FrozenIsometry.change_norm,map_sub,← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le ..) (Real.exp_pos _).le
  change ‖size I L r x (f t x - g t x)^2‖ ≤ 2 * (size I L r x (f t x)^2 + size I L r x (g t x)^2)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h := pow_le_pow_left₀ (size_nonneg ..) hs 2
  nlinarith [sq_nonneg (size I L r x (f t x) - size I L r x (g t x))]

theorem finite_homotopy (f : Fields I L r) (hf : Finite I L r f) : Finite I L r (productHomotopy f) := by
  have hm := MovingHomotopyBound.measurable_homotopy id (weight f) (measurable_weight I L r f hf.1)
  refine ⟨fun t => DensityTransport.U_smooth.continuous.measurable.inv.smul (hm t),?_⟩
  rw [← total_weight,productHomotopy,weight_unweight]
  cases d with
  | zero => simp [MovingHomotopyBound.homotopy]
  | succ k =>
    have hi := (total_weight I L r f).symm ▸ hf.2
    exact (MovingHomotopyBound.homotopy_energy L r I _ (measurable_weight I L r f hf.1) hi).trans_lt
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top (MovingHomotopyBound.bound_lt_top ..)) hi)

theorem form_local (f : Fields I L r) (hf : Finite I L r f) : FormClosure.Local f := by
  intro t i
  have h := locallyIntegrable_of_energy I L r (f t) (hf.1 t) (((finite_iff ..).1 hf).2 t)
  let T : Coeff I L r →L[ℝ] ℂ := ContinuousLinearMap.proj i
  exact fun z => (h z).imp fun S hS => ⟨hS.1,T.integrable_comp hS.2⟩

end AD470.SolverEnergy
