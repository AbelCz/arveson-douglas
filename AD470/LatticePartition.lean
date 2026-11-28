import AD470.LatticeCover
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! A locally finite smooth partition on the explicit complex Euclidean lattice,
with uniform first derivatives for fixed dimension and radius. -/
noncomputable section
open Metric Module Filter Function Set
open scoped BigOperators Topology ContDiff
namespace AD470.LatticePartition
open LatticeCover
variable {d : ℕ} {η : ℝ}

def node (η : ℝ) (a : Index d) : E d := center d (mesh d η) a
def base (d : ℕ) (hη : 0 < η) : ContDiffBump (0 : E d) := ⟨η/2,3*η/4,by positivity,by linarith⟩
def bump (hη : 0 < η) (a : Index d) (x : E d) : ℝ := base d hη (x-node η a)
def denom (d : ℕ) (hη : 0 < η) (x : E d) : ℝ := ∑' a : Index d, bump hη a x
def weight (hη : 0 < η) (a : Index d) (x : E d) : ℝ := bump hη a x / denom d hη x

theorem bump_smooth (hη : 0 < η) (a : Index d) : ContDiff ℝ ∞ (bump hη a) :=
  (base d hη).contDiff.comp (contDiff_id.sub contDiff_const)

theorem bump_nonneg (hη : 0 < η) (a : Index d) (x : E d) : 0 ≤ bump hη a x := (base d hη).nonneg
theorem bump_le_one (hη : 0 < η) (a : Index d) (x : E d) : bump hη a x ≤ 1 := (base d hη).le_one

theorem bump_outside (hη : 0 < η) (a : Index d) (x : E d) (hx : 3*η/4 ≤ dist x (node η a)) :
    bump hη a x = 0 := (base d hη).zero_of_le_dist (by simpa [dist_zero_right,dist_eq_norm] using hx)

theorem nearest_one (hη : 0 < η) (x : E d) :
    bump hη (nearest d (mesh d η) x) x = 1 := (base d hη).one_of_mem_closedBall (by
      simpa [mem_closedBall,dist_eq_norm,node] using (cover d hη x).le)

def active (d : ℕ) (η : ℝ) (x : E d) := nearby d (mesh d η) (η+1) x

theorem local_zero (hη : 0 < η) (x y : E d) (hy : dist y x < 1) (a : Index d) (ha : a ∉ active d η x) :
    bump hη a y = 0 := by
  apply bump_outside
  by_contra! H
  apply ha
  apply contains _ (mesh_pos d hη)
  change dist x (node η a) ≤ η+1
  have ht := dist_triangle x y (node η a)
  rw [dist_comm x y] at ht
  linarith

theorem denom_local (hη : 0 < η) (x : E d) :
    denom d hη =ᶠ[𝓝 x] (fun y => ∑ a ∈ active d η x, bump hη a y) := by
  filter_upwards [ball_mem_nhds x (show (0:ℝ)<1 by norm_num)] with y hy
  exact tsum_eq_sum (local_zero hη x y hy)

theorem denom_smooth (d : ℕ) (hη : 0 < η) : ContDiff ℝ ∞ (denom d hη) :=
  contDiff_iff_contDiffAt.mpr fun x => (ContDiff.sum (fun a _ => bump_smooth hη a)).contDiffAt.congr_of_eventuallyEq (denom_local hη x)

theorem one_le_denom (hη : 0 < η) (x : E d) : 1 ≤ denom d hη x := by
  rw [(denom_local hη x).eq_of_nhds]
  let a := nearest d (mesh d η) x
  have ha : a ∈ active d η x := by
    apply contains _ (mesh_pos d hη)
    exact (cover d hη x).le.trans (by linarith)
  rw [← nearest_one hη x]
  exact Finset.single_le_sum (fun a _ => bump_nonneg hη a x) ha

theorem smooth (hη : 0 < η) (a : Index d) : ContDiff ℝ ∞ (weight hη a) :=
  (bump_smooth hη a).div (denom_smooth d hη) (fun x => (zero_lt_one.trans_le (one_le_denom hη x)).ne')

theorem nonneg (hη : 0 < η) (a : Index d) (x : E d) : 0 ≤ weight hη a x :=
  div_nonneg (bump_nonneg hη a x) (zero_le_one.trans (one_le_denom hη x))

theorem le_one (hη : 0 < η) (a : Index d) (x : E d) : weight hη a x ≤ 1 :=
  (div_le_one (zero_lt_one.trans_le (one_le_denom hη x))).mpr ((bump_le_one hη a x).trans (one_le_denom hη x))

theorem sum_one (hη : 0 < η) (x : E d) : (∑' a : Index d, weight hη a x) = 1 := by
  rw [tsum_eq_sum (s := active d η x) (fun a ha => by
    simp [weight,local_zero hη x x (by simp) a ha])]
  simp only [weight,← Finset.sum_div]
  rw [← (denom_local hη x).eq_of_nhds,div_self (zero_lt_one.trans_le (one_le_denom hη x)).ne']

theorem tsupport_closedBall (hη : 0 < η) (a : Index d) :
    tsupport (weight hη a) ⊆ closedBall (node η a) (3*η/4) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hn
  exact hx (by simp [weight,bump_outside hη a x (le_of_not_ge hn)])

theorem subordinate (hη : 0 < η) (a : Index d) : tsupport (weight hη a) ⊆ ball (node η a) η :=
  (tsupport_closedBall hη a).trans (closedBall_subset_ball (by linarith))

theorem locallyFinite (hη : 0 < η) : LocallyFinite (fun a : Index d => tsupport (weight hη a)) := by
  intro x
  refine ⟨ball x 1,ball_mem_nhds _ (by norm_num),(active d η x).finite_toSet.subset ?_⟩
  rintro a ⟨y,hy₁,hy₂⟩
  have hd := tsupport_closedBall hη a hy₁
  apply contains d (mesh_pos d hη)
  change dist y (node η a) ≤ 3*η/4 at hd
  change dist y x < 1 at hy₂
  have ht := dist_triangle x y (node η a)
  rw [dist_comm x y] at ht
  change dist x (node η a) ≤ η+1
  linarith

theorem bump_derivative_bound (d : ℕ) (hη : 0 < η) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (a : Index d) (x : E d), ‖fderiv ℝ (bump hη a) x‖ ≤ M := by
  have hdiff : ContDiff ℝ ∞ (base d hη : E d → ℝ) := (base d hη).contDiff
  obtain ⟨M,h⟩ := ((base d hη).hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hdiff.continuous_fderiv (by simp))
  refine ⟨M,(norm_nonneg _).trans (h 0),fun a x => ?_⟩
  have hd := (hdiff.differentiable (by simp) (x-node η a)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const (node η a))
  change ‖fderiv ℝ ((base d hη) ∘ fun y => y-node η a) x‖ ≤ M
  simp only [id_eq] at hd
  rw [hd.fderiv,ContinuousLinearMap.comp_id]
  exact h _

theorem first_derivative_bound (d : ℕ) (hη : 0 < η) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (a : Index d) (x : E d), ‖fderiv ℝ (weight hη a) x‖ ≤ B := by
  obtain ⟨M,hM,hb⟩ := bump_derivative_bound d hη
  let N := bound d (mesh d η) (η+1)
  have hd (x : E d) : ‖fderiv ℝ (denom d hη) x‖ ≤ (N:ℝ)*M := by
    rw [(denom_local hη x).fderiv_eq,fderiv_sum (fun a _ => (bump_smooth hη a).differentiable (by simp) x)]
    calc
      _ ≤ ∑ a ∈ active d η x, ‖fderiv ℝ (bump hη a) x‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ active d η x, M := Finset.sum_le_sum fun a _ => hb a x
      _ = _ := by simp [active,card_nearby,N]
  refine ⟨M + N*M,add_nonneg hM (mul_nonneg (Nat.cast_nonneg _) hM),fun a x => ?_⟩
  have hpos (y : E d) : 0 < denom d hη y := zero_lt_one.trans_le (one_le_denom hη y)
  have he : (fun y => denom d hη y * weight hη a y) = bump hη a := by
    funext y
    rw [weight,mul_div_cancel₀ _ (hpos y).ne']
  have hh := fderiv_mul ((denom_smooth d hη).differentiable (by simp) x)
    ((smooth hη a).differentiable (by simp) x)
  rw [he] at hh
  have heq : denom d hη x • fderiv ℝ (weight hη a) x =
      fderiv ℝ (bump hη a) x - weight hη a x • fderiv ℝ (denom d hη) x := eq_sub_of_add_eq hh.symm
  calc
    _ ≤ denom d hη x * ‖fderiv ℝ (weight hη a) x‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (one_le_denom hη x)
    _ = ‖denom d hη x • fderiv ℝ (weight hη a) x‖ := by rw [_root_.norm_smul (denom d hη x) (fderiv ℝ (weight hη a) x),Real.norm_of_nonneg (hpos x).le]
    _ ≤ ‖fderiv ℝ (bump hη a) x‖ + ‖weight hη a x • fderiv ℝ (denom d hη) x‖ := heq ▸ norm_sub_le _ _
    _ ≤ _ := by
      rw [_root_.norm_smul (weight hη a x) (fderiv ℝ (denom d hη) x),Real.norm_of_nonneg (nonneg hη a x)]
      exact add_le_add (hb a x) ((mul_le_of_le_one_left (norm_nonneg _) (le_one hη a x)).trans (hd x))

end AD470.LatticePartition
