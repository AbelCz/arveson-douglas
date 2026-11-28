import AD470.CechLiftSum
import AD470.CechFormsHorizontal
import AD470.CechFactorDerivative

/-! Differentiation of the finite active tuple sums and cancellation of their
Čech coboundaries on the actual sequence of polynomial matrices. -/
noncomputable section
open Set Filter Function Complex
open scoped ContDiff Topology BigOperators
namespace AD470.CechLift
open FixedComplex GaussianTwist WeakDolbeault CechFormsWeights LatticeCover
open WeakPolynomialMatrix ExteriorHomotopy FormRows DescentEnergy
variable {d N : ℕ} {I : Ideal (Poly d)} {T : Tower I} {η : ℝ} {p : Poly d}

private theorem partial_glued (G : LatticeFamily T η N p) (hη : 0 < η) (n : ℕ) (hn : n ≤ N)
    (hr : 10*η < (T.radius n).val) (b : Fin d → Bool) (c : Fin (sequence I T.L n).source)
    (j : Fin d) (x : Space d) :
    dbarCoord j (fun y => glued G hη n hn b y c) x =
      ∑ t : Tuple (active η x) (n+1), dbarCoord j (term G hη hn (ambientTuple t) b c) x := by
  have h := (glued_local G hη n hn b c x).fderiv_eq (𝕜 := ℝ)
  have hd (t : Tuple (active η x) (n+1)) : DifferentiableAt ℝ (term G hη hn (ambientTuple t) b c) x :=
    (term_smooth_partial G hη hn hr _ b c).1.differentiable (by simp) x
  simp only [dbarCoord,h,fderiv_sum (fun t _ => hd t),ContinuousLinearMap.sum_apply,
    ← Finset.sum_div,Finset.sum_add_distrib,Finset.mul_sum]

private theorem partial_neg (j : Fin d) (f : Space d → ℂ) (x : Space d) :
    dbarCoord j (-f) x = -dbarCoord j f x := by
  simp only [dbarCoord,fderiv_neg',ContinuousLinearMap.neg_apply]
  ring

private theorem row_glued (G : LatticeFamily T η N p) (hη : 0 < η) (n : ℕ) (hn : n ≤ N)
    (hr : 10*η < (T.radius n).val) (b : Fin d → Bool) (c : Fin (sequence I T.L n).source)
    (j : Fin d) (x : Space d) :
    dbarCoord j (fun y => row d b (glued G hη n hn) j y c) x =
      ∑ t : Tuple (active η x) (n+1), dbarCoord j (row d b (fun e => term G hη hn (ambientTuple t) e c) j) x := by
  let proj : (Space d → V I T.L n) →+ (Space d → ℂ) :=
    { toFun := fun f y => f y c, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have he := row_map proj d b (glued G hη n hn) j
  change dbarCoord j (proj (row d b (glued G hη n hn) j)) x = _
  rw [← he]
  rcases FormClosure.row_selection (Space d → ℂ) d b j with hz | ⟨e,hp|hm⟩
  · simp [hz,dbarCoord]
  · simp only [hp]
    exact partial_glued G hη n hn hr e c j x
  · simp only [hm,partial_neg,Finset.sum_neg_distrib,neg_inj]
    exact partial_glued G hη n hn hr e c j x

theorem glued_derivative_sum (G : LatticeFamily T η N p) (hη : 0 < η) (n : ℕ) (hn : n ≤ N)
    (hr : 10*η < (T.radius n).val) (b : Fin d → Bool) (c : Fin (sequence I T.L n).source) (x : Space d) :
    (∑ j, dbarCoord j (fun y => row d b (glued G hη n hn) j y c) x) =
      ∑ t : Tuple (active η x) (n+1), (∑ j, dbarCoord j (row d b (CechForms.factor hη n (ambientTuple t)) j) x) *
        localCoefficient G hn (ambientTuple t) c x := by
  simp_rw [row_glued G hη n hn hr b c _ x]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun t _ => term_row_sum G hη hn hr (ambientTuple t) b c x)

private theorem delta_precomp {ι κ M : Type*} [AddCommGroup M] (q : ι → κ) (m : ℕ) (F : Tuple κ m → M)
    (t : Tuple ι (m+1)) : delta m (fun u => F (q ∘ u)) t = delta m F (q ∘ t) := by
  induction m with
  | zero =>
    exact congrArg F (Subsingleton.elim ..)
  | succ m ih =>
    rw [delta,delta]
    congr 1
    change _ = delta m (fun w => F (Fin.cons (q (t 0)) w)) (q ∘ Fin.tail t)
    rw [← ih (fun u => F (Fin.cons (q (t 0)) u)) (Fin.tail t)]
    congr 1
    funext u
    apply congrArg F
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

theorem glued_next_blade (G : LatticeFamily T η N p) (hη : 0 < η) (n : ℕ) (hn : n+1 ≤ N)
    (hr : 10*η < (T.radius (n+1)).val) (b : Fin d → Bool) (c : Fin (sequence I T.L n).source) (x : Space d) :
    down I T.L n (glued G hη (n+1) hn) b x c =
      ∑ t : Tuple (active η x) (n+1), CechForms.blade hη (n+1) (ambientTuple t) b x *
        localCoefficient G (by omega : n ≤ N) (ambientTuple t) c x := by
  let F : Tuple (active η x) (n+1) → ℂ := fun t => localCoefficient G (by omega : n ≤ N) (ambientTuple t) c x
  rw [down,glued_image]
  apply Eq.trans _ (CechFormsHorizontal.horizontal hη x (n+1) F b)
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : CechForms.factor hη (n+1) (ambientTuple t) b x = 0
  · change CechForms.factor hη (n+1) (ambientTuple t) b x * _ = CechForms.factor hη (n+1) (ambientTuple t) b x * _
    simp only [h,zero_mul]
  · obtain ⟨hc,hm⟩ := factor_geometry hη hr (ambientTuple t) b x h
    apply congrArg (CechForms.factor hη (n+1) (ambientTuple t) b x * ·)
    have he := congrFun (G.next n hn (ambientTuple t) hc (physical x) hm) c
    rw [he, delta_value,delta_value]
    exact (delta_precomp Subtype.val (n+1) (fun t => localCoefficient G (by omega : n ≤ N) t c x) t).symm

theorem glued_row (G : LatticeFamily T η N p) (hη : 0 < η) (n : ℕ)
    (hn : n+1 ≤ N) (hr : 10*η < (T.radius n).val) (hs : 10*η < (T.radius (n+1)).val) :
    WeakD (glued G hη n (by omega)) (down I T.L n (glued G hη (n+1) hn)) := by
  apply weakD_of_classical _ _ (glued_smooth G hη n (by omega) hr)
  intro b c x
  rw [glued_derivative_sum G hη n (by omega) hr b c x,glued_next_blade G hη n hn hs b c x]
  simp_rw [CechFactorDerivative.derivative_factor hη n]

end AD470.CechLift
