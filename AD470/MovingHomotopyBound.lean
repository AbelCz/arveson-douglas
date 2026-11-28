import AD470.CoordinateL2
import AD470.ExteriorHomotopy
import AD470.SchwartzCoordinate
import Mathlib.Algebra.GeomSum
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! The half-density coordinate homotopy on representatives of finite moving
energy. The exterior norm counts each ordered component exactly once. -/
noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators
namespace AD470.MovingHomotopyBound
open ProductKernel FixedComplex FrozenTransport GaussianKernelBounds ExteriorHomotopy

abbrev Field {d : ℕ} (I : Ideal (Poly d)) (L n : ℕ) :=
  Coord d → Fin (sequence I L n).source → ℂ
abbrev Bits (r : ℕ) := Fin r → Bool
variable {d r : ℕ} (I : Ideal (Poly d)) (L n : ℕ)

/-- Sum of the squared moving lengths integrated against normalized flat area. -/
def total (f : Form (Field I L n) r) : ℝ≥0∞ :=
  ∑ t, ∫⁻ x, energy I L n (f t) x ∂flat d

def norm (f : Form (Field I L n) r) : ℝ≥0∞ := total I L n f ^ (1/2 : ℝ)

theorem norm_sq (f : Form (Field I L n) r) : norm I L n f ^ 2 = total I L n f := by
  rw [norm, ← ENNReal.rpow_mul_natCast]
  norm_num

private def lens (f : Form (Field I L n) r) (p : Coord d × Bits r) :=
  length I L n p.1 (f p.2 p.1)

private theorem length_family_meas {X V T : Type*} [MeasurableSpace X] [MeasurableSpace V]
    [MeasurableSpace T] [Countable T] [MeasurableSingletonClass T]
    (q : X → V → ℝ) (hq : Measurable (Function.uncurry q))
    (f : T → X → V) (hf : ∀ t, Measurable (f t)) :
    Measurable (fun p : X × T => q p.1 (f p.2 p.1)) :=
  measurable_from_prod_countable fun t => hq.comp (measurable_id.prodMk (hf t))

private theorem lens_meas (f : Form (Field I L n) r) (hf : ∀ t, Measurable (f t)) :
    Measurable (lens I L n f) :=
  length_family_meas (length I L n) (measurable_length I L n) f hf

private theorem norm_eq_lp (f : Form (Field I L n) r) (hf : ∀ t, Measurable (f t)) :
    norm I L n f = eLpNorm (lens I L n f) 2 ((flat d).prod Measure.count) := by
  rw [norm, eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  congr 1
  rw [lintegral_prod _ (((lens_meas I L n f hf).enorm.pow_const 2).aemeasurable)]
  simp_rw [lintegral_count, tsum_fintype]
  have h (x : Coord d) (t : Bits r) :
      ‖lens I L n f (x,t)‖ₑ ^ 2 = energy I L n (f t) x := by
    simp only [lens, energy, length, ← ofReal_norm_eq_enorm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  simp_rw [h]
  exact (lintegral_finset_sum Finset.univ fun t _ => measurable_energy I L n (f t) (hf t)).symm

theorem norm_add_le (f g : Form (Field I L n) r)
    (hf : ∀ t, Measurable (f t)) (hg : ∀ t, Measurable (g t)) :
    norm I L n (f+g) ≤ norm I L n f + norm I L n g := by
  rw [norm_eq_lp I L n (f+g) (fun t => (hf t).add (hg t)), norm_eq_lp I L n f hf, norm_eq_lp I L n g hg]
  apply (eLpNorm_mono_real (f := lens I L n (f+g)) (g := lens I L n f + lens I L n g) _).trans
    (eLpNorm_add_le (lens_meas I L n f hf).aestronglyMeasurable
      (lens_meas I L n g hg).aestronglyMeasurable (by norm_num))
  intro p
  simp only [lens, length, Pi.add_apply, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    ← FrozenIsometry.change_norm, map_add]
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact _root_.norm_add_le _ _

private theorem length_zero (x : Coord d) : length I L n x 0 = 0 := by
  simp [length, ← FrozenIsometry.change_norm]

@[simp] theorem total_zero : total I L n (0 : Form (Field I L n) r) = 0 := by
  simp [total, energy, length_zero]

@[simp] theorem norm_zero : norm I L n (0 : Form (Field I L n) r) = 0 := by
  simp [norm]

theorem total_split (f : Form (Field I L n) (r+1)) :
    total I L n f = total I L n (part false f) + total I L n (part true f) := by
  let e := Fin.consEquiv (fun _ : Fin (r+1) => Bool)
  rw [total, ← e.sum_comp]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

theorem norm_part_le (f : Form (Field I L n) (r+1)) (b : Bool) :
    norm I L n (part b f) ≤ norm I L n f := by
  unfold norm
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  rw [total_split]
  cases b
  · exact le_self_add
  · exact le_add_self

theorem norm_pair_zero (f : Form (Field I L n) r) :
    norm I L n (pair f 0) = norm I L n f := by
  simp [norm,total_split (f := pair f 0),part_pair₀,part_pair₁]

def factor (K : Kind) : ℝ≥0∞ :=
  ENNReal.ofReal (growthConstant I L n) * ENNReal.ofReal (mass (growthDegree I L n) K.q)

theorem factor_lt_top (K : Kind) : factor I L n K < ⊤ :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

def componentOp {s : ℕ} (K : Kind) (j : Fin d) (f : Form (Coord d → Fin s → ℂ) r) :
    Form (Coord d → Fin s → ℂ) r := fun t => operator K j (f t)

theorem component_bound {k : ℕ} (J : Ideal (Poly (k+1))) (j : Fin (k+1)) (K : Kind)
    (f : Form (Field J L n) r) (hf : ∀ t, Measurable (f t)) (hfin : total J L n f < ⊤) :
    norm J L n (componentOp K j f) ≤ factor J L n K * norm J L n f := by
  apply (ENNReal.rpow_le_rpow_iff (z := (2:ℝ)) (by norm_num)).mp
  rw [ENNReal.rpow_two, ENNReal.rpow_two, mul_pow, norm_sq, norm_sq, total, total, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  apply CoordinateL2.coordinate_bound J L n j K (f t) (hf t)
  exact (Finset.single_le_sum (f := fun t => ∫⁻ x, energy J L n (f t) x ∂flat (k+1))
    (fun _ _ => zero_le _) (Finset.mem_univ t)).trans_lt hfin

/-- The Bochner integral recursion on measurable representatives. The allowed list of
coordinates may also be a tail of the full ordered set of coordinates. -/
def homotopy {s : ℕ} : (r : ℕ) → (Fin r → Fin d) → Form (Coord d → Fin s → ℂ) r →
    Form (Coord d → Fin s → ℂ) r
  | 0, _, _ => 0
  | r+1, axes, f =>
      pair (componentOp .cauchyGreen (axes 0) (part true f) +
        componentOp .bargmann (axes 0) (homotopy r (Fin.tail axes) (part false f))) 0

theorem measurable_homotopy {s : ℕ} (axes : Fin r → Fin d) (f : Form (Coord d → Fin s → ℂ) r)
    (hf : ∀ t, Measurable (f t)) : ∀ t, Measurable (homotopy r axes f t) := by
  induction r with
  | zero => intro t; exact measurable_const
  | succ r ih =>
    intro t
    cases hb : t 0
    · simp only [homotopy,pair,hb, Bool.false_eq_true, if_false, Pi.add_apply]
      exact (measurable_operator _ _ _ (hf _)).add
        (measurable_operator _ _ _ (ih (Fin.tail axes) (part false f) (fun _ => hf _) _))
    · simp only [homotopy,pair,hb,if_true]
      exact measurable_const

def bound (r : ℕ) : ℝ≥0∞ :=
  factor I L n .cauchyGreen * ∑ i ∈ Finset.range r, factor I L n .bargmann ^ i

theorem bound_succ : bound I L n (r+1) =
    factor I L n .cauchyGreen + factor I L n .bargmann * bound I L n r := by
  unfold bound
  rw [geom_sum_succ]
  ring

theorem bound_lt_top : bound I L n r < ⊤ := by
  apply ENNReal.mul_lt_top (factor_lt_top ..)
  exact ENNReal.sum_lt_top.mpr fun i _ => ENNReal.pow_lt_top (factor_lt_top ..)

theorem norm_lt_top_iff (f : Form (Field I L n) r) :
    norm I L n f < ⊤ ↔ total I L n f < ⊤ :=
  ENNReal.rpow_lt_top_iff_of_pos (by norm_num)

/-- Exact geometric-series bound for the coordinate homotopy. All intermediate
kernels are the actual half-density normalized Bochner integrals. -/
theorem homotopy_bound {k : ℕ} (J : Ideal (Poly (k+1))) (axes : Fin r → Fin (k+1))
    (f : Form (Field J L n) r) (hf : ∀ t, Measurable (f t)) (hfin : total J L n f < ⊤) :
    norm J L n (homotopy r axes f) ≤ bound J L n r * norm J L n f := by
  induction r with
  | zero => simp [homotopy]
  | succ r ih =>
    let u := part false f
    let v := part true f
    let H := homotopy r (Fin.tail axes) u
    have hu : ∀ t, Measurable (u t) := fun t => hf _
    have hv : ∀ t, Measurable (v t) := fun t => hf _
    have hH : ∀ t, Measurable (H t) := measurable_homotopy _ _ hu
    have hm := (norm_lt_top_iff J L n f).mpr hfin
    have hlu := norm_part_le J L n f false
    have hlv := norm_part_le J L n f true
    have hin := ih (Fin.tail axes) u hu ((norm_lt_top_iff J L n u).mp (hlu.trans_lt hm))
    have hfinite : total J L n H < ⊤ := (norm_lt_top_iff J L n H).mp
      (hin.trans_lt (ENNReal.mul_lt_top (bound_lt_top J L n) (hlu.trans_lt hm)))
    have hc := component_bound L n J (axes 0) .cauchyGreen v hv
      ((norm_lt_top_iff J L n v).mp (hlv.trans_lt hm))
    have hp := component_bound L n J (axes 0) .bargmann H hH hfinite
    rw [homotopy, norm_pair_zero, bound_succ, add_mul, mul_assoc]
    exact (norm_add_le J L n _ _
      (fun t => measurable_operator _ _ _ (hv t)) (fun t => measurable_operator _ _ _ (hH t))).trans
      (add_le_add (hc.trans (mul_le_mul_left' hlv _))
        (hp.trans (mul_le_mul_left' (hin.trans (mul_le_mul_left' hlu _)) _)))

/-- The full ordered exterior form bound in terms of the sum of squared
component energies, with no loss proportional to the number of components. -/
theorem homotopy_energy {k : ℕ} (J : Ideal (Poly (k+1))) (f : Form (Field J L n) (k+1))
    (hf : ∀ t, Measurable (f t)) (hfin : total J L n f < ⊤) :
    total J L n (homotopy (k+1) id f) ≤ bound J L n (k+1)^2 * total J L n f := by
  have h := pow_le_pow_left' (homotopy_bound L n J id f hf hfin) 2
  simpa only [mul_pow, norm_sq] using h

/-- The full recursion respects the product almost-everywhere equivalence
relation componentwise. -/
theorem homotopy_congr_ae_of_coordinate {k s : ℕ}
    (hcoord : ∀ (j : Fin (k+1)) (K : Kind) {v w : Coord (k+1) → Fin s → ℂ},
      v =ᵐ[flat (k+1)] w → operator K j v =ᵐ[flat (k+1)] operator K j w)
    (axes : Fin r → Fin (k+1))
    {f g : Form (Coord (k+1) → Fin s → ℂ) r} (h : ∀ t, f t =ᵐ[flat (k+1)] g t) :
    ∀ t, homotopy r axes f t =ᵐ[flat (k+1)] homotopy r axes g t := by
  induction r with
  | zero => intro t; rfl
  | succ r ih =>
    intro t
    cases hb : t 0
    · simp only [homotopy,pair,hb,Bool.false_eq_true,if_false,Pi.add_apply]
      exact (hcoord (axes 0) .cauchyGreen (h _)).add
        (hcoord (axes 0) .bargmann
          (ih (Fin.tail axes) (f := part false f) (g := part false g) (fun t => h _) (Fin.tail t)))
    · simp only [homotopy,pair,hb,if_true]
      rfl

/-- The coordinate kernels preserve the vector-valued Schwartz core and are
linear there. -/
def coreOp {s : ℕ} (K : Kind) (j : Fin d) :
    SchwartzMap (Coord d) (Fin s → ℂ) →+ SchwartzMap (Coord d) (Fin s → ℂ) :=
  (SchwartzKernel.coordinateCLM K j).toLinearMap.toAddMonoidHom

def forgetCore {s : ℕ} (f : Form (SchwartzMap (Coord d) (Fin s → ℂ)) r) :
    Form (Coord d → Fin s → ℂ) r := fun t => ⇑(f t)

/-- On the Schwartz core the Bochner recursion is pointwise exactly the
algebraic exterior homotopy instantiated with the coordinate kernel maps. -/
theorem schwartz_agrees {s : ℕ} (axes : Fin r → Fin d)
    (f : Form (SchwartzMap (Coord d) (Fin s → ℂ)) r) :
    forgetCore (ExteriorHomotopy.homotopy r (fun i => coreOp .cauchyGreen (axes i))
      (fun i => coreOp .bargmann (axes i)) f) = homotopy r axes (forgetCore f) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext t x
    cases hb : t 0
    · simp only [forgetCore, ExteriorHomotopy.homotopy, homotopy, pair, hb,
        Bool.false_eq_true, if_false, Pi.add_apply, lift, SchwartzMap.add_apply]
      change _ + _ = _ + _
      congr 1
      · exact SchwartzKernel.coordinateCLM_apply _ _ _ _
      · rw [show ∀ a : SchwartzMap (Coord d) (Fin s → ℂ),
            (coreOp .bargmann (axes 0) a) x = operator .bargmann (axes 0) a x
            from fun a => SchwartzKernel.coordinateCLM_apply _ _ a x]
        exact congrArg (fun F => operator .bargmann (axes 0) (F (Fin.tail t)) x)
          (ih (Fin.tail axes) (part false f))
    · simp only [forgetCore,ExteriorHomotopy.homotopy,homotopy,pair,hb,if_true]
      rfl

end AD470.MovingHomotopyBound
