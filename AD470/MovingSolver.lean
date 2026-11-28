import AD470.DensityTransport
import AD470.MovingHomotopyBound
import AD470.FormRows

/-! The product operator on physical field representatives. Its input norm
contains both the moving fiber metric and the Gaussian weight. -/
noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators
namespace AD470.MovingSolver
open FixedComplex ProductKernel ExteriorHomotopy
open MovingHomotopyBound (Field)
variable {d : ℕ} (J : Ideal (Poly d)) (L n : ℕ)

abbrev Fields := Form (Field J L n) d

def weight {s : ℕ} (f : Form (Coord d → Fin s → ℂ) d) :
    Form (Coord d → Fin s → ℂ) d := fun t x => DensityTransport.U x • f t x

def unweight {s : ℕ} (f : Form (Coord d → Fin s → ℂ) d) :
    Form (Coord d → Fin s → ℂ) d := fun t x => (DensityTransport.U x)⁻¹ • f t x

theorem weight_unweight {s : ℕ} (f : Form (Coord d → Fin s → ℂ) d) :
    weight (unweight f) = f := by
  funext t x
  simp [weight,unweight,smul_smul,DensityTransport.U_ne]

def productHomotopy {s : ℕ} (f : Form (Coord d → Fin s → ℂ) d) :
    Form (Coord d → Fin s → ℂ) d := unweight (MovingHomotopyBound.homotopy d id (weight f))

private theorem lowers {s r : ℕ} (axes : Fin r → Fin d) (u : Form (Coord d → Fin s → ℂ) r)
    (p : ℕ) (h : Pure u (p+1)) : Pure (MovingHomotopyBound.homotopy r axes u) p := by
  induction r with
  | zero => intro t _; rfl
  | succ r ih =>
    have h₀ : Pure (part false u) (p+1) :=
      fun t ht => h (Fin.cons false t) (by simpa [weight_cons] using ht)
    have h₁ : Pure (part true u) p := by
      intro t ht
      apply h
      simp only [weight_cons,if_true]
      omega
    intro t ht
    cases hb : t 0
    · have he : ExteriorHomotopy.weight t = ExteriorHomotopy.weight (Fin.tail t) := by
        calc
          _ = ExteriorHomotopy.weight (Fin.cons (t 0) (Fin.tail t)) := by rw [Fin.cons_self_tail]
          _ = _ := by simp [weight_cons,hb]
      have hne := he ▸ ht
      have hh := ih (Fin.tail axes) (part false u) h₀ (Fin.tail t) hne
      funext x
      simp [MovingHomotopyBound.homotopy,pair,hb,MovingHomotopyBound.componentOp,
        h₁ _ hne,hh,operator]
    · simp [MovingHomotopyBound.homotopy,pair,hb]

theorem productHomotopy_lowers {s : ℕ} (f : Form (Coord d → Fin s → ℂ) d)
    (p : ℕ) (hp : Pure f (p+1)) : Pure (productHomotopy f) p := by
  have hw : Pure (weight f) (p+1) := by
    intro t ht
    funext x
    simp [weight,hp t ht]
  intro t ht
  have hz := lowers id _ p hw t ht
  funext x
  simp [productHomotopy,unweight,hz]

def total (f : Fields J L n) : ℝ≥0∞ :=
  ∑ t, ∫⁻ x, ENNReal.ofReal (GraphCore.size J L n x (f t x)) ^ 2 ∂flat d

def norm (f : Fields J L n) : ℝ := (total J L n f ^ (1/2 : ℝ)).toReal

theorem size_weight (f : Fields J L n) (t) (x) :
    length J L n x (weight f t x) = GraphCore.size J L n x (f t x) := by
  let z : EuclideanSpace ℂ (Fin d) := (WithLp.equiv 2 _).symm x
  change GaussianTwist.fiber J L n z (DensityTransport.U x • f t x) =
    GaussianTwist.half z * GaussianTwist.fiber J L n z (f t x)
  rw [GaussianTwist.fiber_smul]
  have h : DensityTransport.U x = (GaussianTwist.half z : ℂ) := DensityTransport.euclidean_half z
  rw [h,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ GaussianTwist.half z from (Real.exp_pos _).le)]

theorem total_weight (f : Fields J L n) :
    MovingHomotopyBound.total J L n (weight f) = total J L n f := by
  simp only [MovingHomotopyBound.total,total,energy,size_weight]

theorem measurable_weight (f : Fields J L n) (hf : ∀ t, Measurable (f t)) :
    ∀ t, Measurable (weight f t) := fun t => DensityTransport.U_smooth.continuous.measurable.smul (hf t)

theorem productHomotopy_norm_le (f : Fields J L n) (hf : ∀ t, Measurable (f t))
    (hfin : total J L n f < ⊤) :
    norm J L n (productHomotopy f) ≤ (MovingHomotopyBound.bound J L n d).toReal * norm J L n f := by
  cases d with
  | zero => simp [norm,← total_weight,productHomotopy,weight_unweight,MovingHomotopyBound.homotopy,
      MovingHomotopyBound.bound]
  | succ k =>
    have hi := (total_weight J L n f).symm ▸ hfin
    have hh := MovingHomotopyBound.homotopy_bound L n J id (weight f) (measurable_weight J L n f hf) hi
    have hr := ENNReal.mul_lt_top (MovingHomotopyBound.bound_lt_top (r := k+1) J L n)
      ((MovingHomotopyBound.norm_lt_top_iff J L n _).2 hi)
    rw [norm,norm,← total_weight,← total_weight,productHomotopy,weight_unweight,← ENNReal.toReal_mul]
    exact (ENNReal.toReal_le_toReal (hh.trans_lt hr).ne hr.ne).2 hh

/-- The remaining distributional equation for this concrete operator on all
finite-energy positive-degree fields. A proposition stating the outstanding
claim allows its signature to be checked independently of any proof. -/
def ClosedEquation : Prop :=
  ∀ (q : ℕ) (_ : q + 1 ≤ d) (f : Fields J L n), (∀ t, Measurable (f t)) →
    total J L n f < ⊤ → Pure f (q+1) → FormRows.WeakD f 0 →
    FormRows.WeakD (productHomotopy f) f

end AD470.MovingSolver
