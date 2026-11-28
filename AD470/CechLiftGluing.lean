import AD470.CechLiftFamily
import AD470.CechLiftRegularity
import AD470.CechForms
import AD470.FormClosure

/-! Smooth global coefficient functions from tuple cochains. A scalar
partition factor supported in their holomorphy region supplies the extension
across its boundary. -/
noncomputable section
open Set Metric Complex Filter
open scoped ContDiff Topology
namespace AD470.CechLift
open FixedComplex GaussianTwist WeakDolbeault CechFormsWeights LatticeCover
variable {d : ℕ}

theorem partial_holomorphic {f : Space d → ℂ} {x : Space d} (j : Fin d) (hf : DifferentiableAt ℂ f x) :
    dbarCoord j f x = 0 := by
  rw [dbarCoord,(hf.hasFDerivAt.restrictScalars ℝ).fderiv]
  have hi : (Pi.single j I : Space d) = I • (Pi.single j (1:ℂ) : Space d) := by
    funext i
    by_cases hj : i=j
    · subst i; simp
    · simp [Pi.single_eq_of_ne hj]
  rw [hi]
  change ((fderiv ℂ f x) (Pi.single j 1) + I * (fderiv ℂ f x) (I • (Pi.single j (1:ℂ) : Space d)))/2=0
  simp only [map_smul,smul_eq_mul,← mul_assoc,Complex.I_mul_I,neg_one_mul,add_neg_cancel,zero_div]

/-- At each point of the closed support it suffices to know holomorphy on
some open neighborhood. Outside the closed support the product locally vanishes. -/
theorem local_product {φ g : Space d → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hg : ∀ x ∈ tsupport φ, ∃ S : Set (Space d), IsOpen S ∧ x ∈ S ∧ DifferentiableOn ℂ g S) :
    ContDiff ℝ ∞ (fun x => φ x * g x) ∧ ∀ j x,
      dbarCoord j (fun y => φ y*g y) x = dbarCoord j φ x * g x := by
  have he {x} (hx : x ∉ tsupport φ) : (fun y => φ y*g y) =ᶠ[𝓝 x] (fun _ => (0:ℂ)) := by
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp only [hy,Pi.zero_apply,zero_mul]
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport φ
    · obtain ⟨S,hS,hxS,hd⟩ := hg x hx
      exact hφ.contDiffAt.mul (Regularity.smooth_at hS hd hxS)
    · exact contDiffAt_const.congr_of_eventuallyEq (he hx)
  · intro j x
    by_cases hx : x ∈ tsupport φ
    · obtain ⟨S,hS,hxS,hd⟩ := hg x hx
      have h := hd.differentiableAt (hS.mem_nhds hxS)
      rw [partial_mul j φ g x (hφ.differentiable (by simp) x) (h.restrictScalars ℝ),
        partial_holomorphic j h,mul_zero,zero_add]
    · rw [dbarCoord,dbarCoord,(he hx).fderiv_eq (𝕜 := ℝ),fderiv_of_not_mem_tsupport ℝ hx]
      simp

variable {I : Ideal (Poly d)} {T : Tower I} {η : ℝ} {N : ℕ} {p : Poly d}
abbrev LatticeFamily (T : Tower I) (η : ℝ) (N : ℕ) (p : Poly d) :=
  Family T (LatticePartition.node η) η N p

def localCoefficient (G : LatticeFamily T η N p) {n : ℕ} (hn : n ≤ N)
    (t : Tuple (Index d) (n+1)) (c : Fin (sequence I T.L n).source) (x : Space d) : ℂ :=
  (G.stage n hn).cochain t (physical x) c

def term (G : LatticeFamily T η N p) (hη : 0 < η) {n : ℕ} (hn : n ≤ N)
    (t : Tuple (Index d) (n+1)) (b : Fin d → Bool) (c : Fin (sequence I T.L n).source) (x : Space d) : ℂ :=
  CechForms.factor hη n t b x * localCoefficient G hn t c x

theorem term_smooth_partial (G : LatticeFamily T η N p) (hη : 0 < η) {n : ℕ} (hn : n ≤ N)
    (hr : 10*η < (T.radius n).val) (t : Tuple (Index d) (n+1)) (b : Fin d → Bool) (c : Fin (sequence I T.L n).source) :
    ContDiff ℝ ∞ (term G hη hn t b c) ∧ ∀ j x, dbarCoord j (term G hη hn t b c) x =
      dbarCoord j (CechForms.factor hη n t b) x * localCoefficient G hn t c x := by
  apply local_product (CechForms.factor_smooth hη n t b)
  intro x hx
  have hall := CechForms.factor_support hη n t b hx
  have hcl := clique_of_common_point (LatticePartition.node η) t η (x := physical x)
    (fun i => (hall i).trans (by linarith))
  let e := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin d => ℂ)).symm
  let S := ball (LatticePartition.node η (t 0)) (2*(T.radius n).val)
  refine ⟨e ⁻¹' S,isOpen_ball.preimage e.continuous,?_,?_⟩
  · change dist (physical x) _ < _
    linarith [hall 0]
  · exact ((differentiableOn_pi.mp ((G.stage n hn).holo t hcl)) c).comp e.differentiable.differentiableOn
      (fun _ h => h)

private theorem partial_neg' (f : Space d → ℂ) (j : Fin d) (x : Space d) :
    dbarCoord j (-f) x = -dbarCoord j f x := by
  simp only [dbarCoord, fderiv_neg', ContinuousLinearMap.neg_apply]
  ring

theorem term_row_partial (G : LatticeFamily T η N p) (hη : 0 < η) {n : ℕ} (hn : n ≤ N)
    (hr : 10*η < (T.radius n).val) (t : Tuple (Index d) (n+1)) (b : Fin d → Bool)
    (j : Fin d) (c : Fin (sequence I T.L n).source) (x : Space d) :
    dbarCoord j (FormRows.row d b (fun e => term G hη hn t e c) j) x =
      dbarCoord j (FormRows.row d b (fun e => CechForms.factor hη n t e) j) x *
      localCoefficient G hn t c x := by
  rcases FormClosure.row_selection (Space d → ℂ) d b j with hz | ⟨e,hp|hm⟩
  · rw [hz,hz]
    simp [dbarCoord]
  · rw [hp,hp]
    exact (term_smooth_partial G hη hn hr t e c).2 j x
  · rw [hm,hm,partial_neg',partial_neg',(term_smooth_partial G hη hn hr t e c).2 j x,neg_mul]

theorem term_row_sum (G : LatticeFamily T η N p) (hη : 0 < η) {n : ℕ} (hn : n ≤ N)
    (hr : 10*η < (T.radius n).val) (t : Tuple (Index d) (n+1)) (b : Fin d → Bool)
    (c : Fin (sequence I T.L n).source) (x : Space d) :
    (∑ j, dbarCoord j (FormRows.row d b (fun e => term G hη hn t e c) j) x) =
      (∑ j, dbarCoord j (FormRows.row d b (fun e => CechForms.factor hη n t e) j) x) *
        localCoefficient G hn t c x := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun j _ => term_row_partial G hη hn hr t b j c x)

end AD470.CechLift
