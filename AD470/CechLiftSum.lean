import AD470.CechLiftGluing
import AD470.DescentEnergy
import AD470.VacuumLift

/-! The globally defined ordered Čech sums and their local finite-sum formulas. -/
noncomputable section
open Set Metric Filter Function Complex
open scoped ContDiff Topology BigOperators
namespace AD470.CechLift
open FixedComplex GaussianTwist WeakDolbeault CechFormsWeights LatticeCover
open WeakPolynomialMatrix ExteriorHomotopy FormRows DescentEnergy
variable {d N : ℕ} {I : Ideal (Poly d)} {T : Tower I} {η : ℝ} {p : Poly d}

def glued (G : LatticeFamily T η N p) (hη : 0 < η) (n : ℕ) (hn : n ≤ N) :
    MovingSolver.Fields I T.L n :=
  fun b x c => ∑' t : Tuple (Index d) (n+1), term G hη hn t b c x

def ambientTuple {m : ℕ} {x : Space d} (t : Tuple (active η x) m) : Tuple (Index d) m := fun i => t i

theorem glued_local (G : LatticeFamily T η N p) (hη : 0 < η) (n : ℕ) (hn : n ≤ N)
    (b : Fin d → Bool) (c : Fin (sequence I T.L n).source) (x : Space d) :
    (fun y => glued G hη n hn b y c) =ᶠ[𝓝 x] fun y =>
      ∑ t : Tuple (active η x) (n+1), term G hη hn (ambientTuple t) b c y := by
  have he : (fun y : Space d => physical y) ⁻¹' ball (physical x) 1 ∈ 𝓝 x :=
    (chart d).continuous.continuousAt (ball_mem_nhds _ zero_lt_one)
  filter_upwards [he] with y hy
  let embed : Tuple (active η x) (n+1) → Tuple (Index d) (n+1) := ambientTuple
  have hinj : Injective embed := fun u v h => funext fun i => Subtype.ext (congrFun h i)
  have hs : support (fun t => term G hη hn t b c y) ⊆ range embed := by
    intro t ht
    have hf : CechForms.factor hη n t b y ≠ 0 := fun h => ht (by simp [term,h])
    have hall := CechForms.factor_support hη n t b (subset_closure hf)
    refine ⟨fun i => ⟨t i,?_⟩,rfl⟩
    apply contains d (mesh_pos d hη)
    change dist (physical x) (LatticePartition.node η (t i)) ≤ η+1
    have hdist := dist_triangle (physical x) (physical y) (LatticePartition.node η (t i))
    change dist (physical y) (physical x) < 1 at hy
    rw [dist_comm (physical x) (physical y)] at hdist
    linarith [hall i]
  exact (hinj.tsum_eq hs).symm.trans (tsum_fintype _)

theorem glued_smooth (G : LatticeFamily T η N p) (hη : 0 < η) (n : ℕ) (hn : n ≤ N)
    (hr : 10*η < (T.radius n).val) (b : Fin d → Bool) (c : Fin (sequence I T.L n).source) :
    ContDiff ℝ ∞ (fun x => glued G hη n hn b x c) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  apply ContDiffAt.congr_of_eventuallyEq _ (glued_local G hη n hn b c x)
  exact (ContDiff.sum fun t _ => (term_smooth_partial G hη hn hr (ambientTuple t) b c).1).contDiffAt

theorem glued_pure (G : LatticeFamily T η N p) (hη : 0 < η) (n : ℕ) (hn : n ≤ N) :
    Pure (glued G hη n hn) n := by
  intro b hb
  funext x c
  simp [glued,term,CechForms.factor_pure hη n _ b hb]

theorem glued_image (G : LatticeFamily T η N p) (hη : 0 < η) (n : ℕ) (hn : n ≤ N)
    (b : Fin d → Bool) (x : Space d) (c : Fin (sequence I T.L n).target) :
    act (P I T.L n) (glued G hη n hn) b x c =
      ∑ t : Tuple (active η x) (n+1), CechForms.factor hη n (ambientTuple t) b x *
        image I T.L n (physical x) ((G.stage n hn).cochain (ambientTuple t) (physical x)) c := by
  change (∑ i, MvPolynomial.eval x ((P I T.L n) c i) * glued G hη n hn b x i) = _
  simp_rw [(glued_local G hη n hn b _ x).eq_of_nhds, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  change (∑ i, MvPolynomial.eval x ((P I T.L n) c i) *
    (CechForms.factor hη n (ambientTuple t) b x * localCoefficient G hn (ambientTuple t) i x)) =
    _ * ∑ i, MvPolynomial.eval x ((P I T.L n) c i) * localCoefficient G hn (ambientTuple t) i x
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => mul_left_comm ..)

theorem factor_geometry (hη : 0 < η) {n : ℕ} (hr : 10*η < (T.radius n).val) (t : Tuple (Index d) (n+1)) (b) (x : Space d)
    (h : CechForms.factor hη n t b x ≠ 0) :
    Clique (LatticePartition.node η) η t ∧ physical x ∈ ball (LatticePartition.node η (t 0)) (2*(T.radius n).val) := by
  have hall := CechForms.factor_support hη n t b (subset_closure h)
  exact ⟨clique_of_common_point _ t η (x := physical x) (fun i => (hall i).trans (by linarith)),
    mem_ball.mpr (by linarith [hall 0])⟩

theorem glued_seed (G : LatticeFamily T η N p) (hη : 0 < η) (hr : 10*η < (T.radius 0).val) (x : Space d) :
    act (P I T.L 0) (glued G hη 0 (Nat.zero_le _)) (VacuumLift.vacuum d) x 0 = MvPolynomial.eval x p := by
  rw [glued_image]
  let b := VacuumLift.vacuum d
  have hw : ExteriorHomotopy.weight b = 0 := by simp [b,ExteriorHomotopy.weight,VacuumLift.vacuum]
  let eqv := Equiv.funUnique (Fin 1) ↥(active η x)
  calc
    _ = ∑ t : Tuple (active η x) 1, CechForms.factor hη 0 (ambientTuple t) b x * MvPolynomial.eval x p := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : CechForms.factor hη 0 (ambientTuple t) b x = 0
      · change CechForms.factor hη 0 (ambientTuple t) b x * _ = CechForms.factor hη 0 (ambientTuple t) b x * _
        simp only [h,zero_mul]
      · obtain ⟨hc,hm⟩ := factor_geometry hη hr (ambientTuple t) b x h
        exact congrArg (_ * ·) (G.first _ hc _ hm)
    _ = (∑ a : active η x, χ hη a x) * MvPolynomial.eval x p := by
      rw [Finset.sum_mul]
      exact Fintype.sum_equiv eqv _ _ (fun t => by simp [eqv,CechForms.factor,CechForms.blade,CechForms.scalar,hw,ambientTuple])
    _ = _ := by rw [Finset.sum_coe_sort (active η x) (fun a => χ hη a x),(χ_sum_local hη x).eq_of_nhds,one_mul]

end AD470.CechLift
