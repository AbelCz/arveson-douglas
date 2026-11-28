import AD470.CechLiftCochains
import AD470.GaussianSubmean

/-! A single coherent family of local lift cochains for every finite
truncation. Its bounds use only the polynomial on the enlarged ball about
the current tuple center. -/
noncomputable section
open Metric
namespace AD470.CechLift
open FixedComplex GaussianTwist GaussianSubmean
variable {d : ℕ} {I : Ideal (Poly d)} {ι : Type*}

private theorem supMajor (p : Poly d) (a : E d) (R : ℝ) :
    BddAbove ((fun z => ‖evalP p z‖*half z) '' ball a R) := by
  refine ⟨Real.sqrt (Real.exp 1 * (d.factorial : ℝ) * mass (evalP p) a (R+1)),?_⟩
  rintro y ⟨z,hz,rfl⟩
  exact lift_input _ (evalP_holomorphic p) a R z hz

theorem unit_budget (p : Poly d) (a : E d) (z : E d) (hz : z ∈ ball a 1) :
    ‖evalP p z‖*half z ≤ localSup (evalP p) a 1 :=
  le_csSup (supMajor p a 1) ⟨z,hz,rfl⟩

theorem peak_local (p : Poly d) (a : ι → E d) {η : ℝ} {n : ℕ} (t : Tuple ι (n+1))
    (ht : Clique a η t) :
    peak (fun i => localSup (evalP p) (a i) 1) t ≤ localSup (evalP p) (a (t 0)) (1+2*η) := by
  apply Finset.sup'_le
  intro i _
  apply csSup_le
  · exact ⟨_,a (t i),mem_ball_self zero_lt_one,rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    apply le_csSup (supMajor p _ _)
    refine ⟨z,?_,rfl⟩
    exact lt_of_le_of_lt (dist_triangle z (a (t i)) (a (t 0))) (add_lt_add_of_lt_of_le (mem_ball.mp hz) (ht i 0))

/-- The domain at each stage is the set of tuples whose centers are within
2η of one another. This contains all tuples with intersecting η-supported
partition functions. No assumption on intersections is needed to choose
lifts at other tuples in this domain. -/
theorem clique_of_common_point (a : ι → E d) {n : ℕ} (t : Tuple ι n) (η : ℝ)
    {x : E d} (hx : ∀ i, dist x (a (t i)) ≤ η) : Clique a η t := by
  intro i j
  exact (dist_triangle (a (t i)) x (a (t j))).trans (by rw [dist_comm (a (t i)) x]; linarith [hx i,hx j])

structure Family (T : Tower I) (a : ι → E d) (η : ℝ) (N : ℕ) (p : Poly d) where
  stage : ∀ n, n ≤ N → Level T a η (fun i => localSup (evalP p) (a i) 1) n
  first : SeedEq T a η p (stage 0 (Nat.zero_le _)).cochain
  next : ∀ n (hn : n+1 ≤ N), FaceEq T a η (stage n (by omega)).cochain (stage (n+1) hn).cochain

theorem family_exists (T : Tower I) (a : ι → E d) {η : ℝ} (N : ℕ)
    (hη : ∀ n ≤ N, 10*η < (T.radius n).val) (p : Poly d) (hp : p ∈ I) :
    Nonempty (Family T a η N p) := by
  let W (i : ι) := localSup (evalP p) (a i) 1
  have hstart := initial T a (hη 0 (Nat.zero_le _)) p hp W (fun i => unit_budget p (a i))
  let s : ∀ n, n ≤ N → Level T a η W n := fun n =>
    Nat.recOn n (fun _ => hstart.choose) (fun j prev hj =>
      (successor T a W (hη j (by omega)) (hη (j+1) hj) (prev (by omega))).choose)
  exact ⟨⟨s,hstart.choose_spec,fun n hn =>
    (successor T a W (hη n (by omega)) (hη (n+1) hn) (s n (by omega))).choose_spec⟩⟩

theorem Family.local_estimate {T : Tower I} {a : ι → E d} {η : ℝ} {N : ℕ} {p : Poly d}
    (G : Family T a η N p) (n : ℕ) (hn : n ≤ N) (t : Tuple ι (n+1)) (ht : Clique a η t)
    (z : E d) (hz : z ∈ ball (a (t 0)) (2*(T.radius n).val)) :
    size I T.L n z ((G.stage n hn).cochain t z) ≤ allowance T n * localSup (evalP p) (a (t 0)) (1+2*η) :=
  ((G.stage n hn).est t ht z hz).trans (mul_le_mul_of_nonneg_left (peak_local p a t ht) (allowance_nonneg T n))

/-- Fix the ideal and maximum cochain degree before the cover, polynomial,
or evaluation point. The matrix cutoffs, analytic radii and loss constants
are common to every subsequent choice. -/
theorem uniform_cochains (I : Ideal (Poly d)) (N : ℕ) :
    ∃ T : Tower I, ∃ η : ℝ, 0 < η ∧ (∀ n ≤ N, 10*η < (T.radius n).val) ∧
      ∀ (a : ι → E d) (p : Poly d), p ∈ I → Nonempty (Family T a η N p) := by
  obtain ⟨T⟩ := tower_exists I
  obtain ⟨η,hpos,hη⟩ := finite_scale T N
  exact ⟨T,η,hpos,hη,fun a p hp => family_exists T a N hη p hp⟩

end AD470.CechLift
