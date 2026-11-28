import AD470.GaussianBallMeasure
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval

/-! A scaled integer lattice in real orthonormal coordinates of complex Euclidean space.
The explicit uniform count also holds for closed enlarged balls. -/
noncomputable section
open Metric Module
open scoped BigOperators Topology
namespace AD470.LatticeCover
abbrev E (d : ℕ) := EuclideanSpace ℂ (Fin d)
abbrev Dim (d : ℕ) := finrank ℝ (E d)
abbrev Index (d : ℕ) := Fin (Dim d) → ℤ

def basis (d : ℕ) := stdOrthonormalBasis ℝ (E d)

def center (d : ℕ) (h : ℝ) (a : Index d) : E d :=
  (basis d).repr.symm ((WithLp.equiv 2 _).symm fun j => h*(a j:ℝ))

@[simp] theorem repr_center (d : ℕ) (h : ℝ) (a : Index d) (j : Fin (Dim d)) :
    (basis d).repr (center d h a) j = h*(a j:ℝ) := by simp [center]

def nearest (d : ℕ) (h : ℝ) (x : E d) : Index d := fun j => round ((basis d).repr x j/h)

private theorem coordinate_round (d : ℕ) {h : ℝ} (hh : 0 < h) (x : E d) (j : Fin (Dim d)) :
    |(basis d).repr x j-h*(nearest d h x j:ℝ)| ≤ h/2 := by
  let y := (basis d).repr x j
  let r := (nearest d h x j:ℝ)
  change |y-h*r| ≤ h/2
  rw [show y-h*r = (y/h-r)*h by rw [sub_mul,div_mul_cancel₀ _ hh.ne']; ring,abs_mul,abs_of_pos hh]
  exact (mul_le_mul_of_nonneg_right (abs_sub_round (y/h)) hh.le).trans_eq (by ring)

theorem dist_nearest (d : ℕ) {h : ℝ} (hh : 0 < h) (x : E d) :
    dist x (center d h (nearest d h x)) ≤ (Dim d:ℝ)*(h/2) := by
  let v := x-center d h (nearest d h x)
  change ‖v‖ ≤ _
  calc
    _ = ‖∑ j, (basis d).repr v j • basis d j‖ := congrArg norm ((basis d).sum_repr v).symm
    _ ≤ ∑ j, ‖(basis d).repr v j • basis d j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin (Dim d), h/2 := Finset.sum_le_sum fun j _ => by
      simpa [v,norm_smul,Real.norm_eq_abs,PiLp.sub_apply] using coordinate_round d hh x j
    _ = _ := by simp

def mesh (d : ℕ) (η : ℝ) : ℝ := η / ((Dim d:ℝ)+1)

theorem mesh_pos (d : ℕ) {η : ℝ} (hη : 0 < η) : 0 < mesh d η := div_pos hη (by positivity)

theorem cover (d : ℕ) {η : ℝ} (hη : 0 < η) (x : E d) :
    dist x (center d (mesh d η) (nearest d (mesh d η) x)) < η/2 := by
  apply (dist_nearest d (mesh_pos d hη) x).trans_lt
  have hp : 0 < (Dim d:ℝ)+1 := by positivity
  unfold mesh
  rw [show (Dim d:ℝ)*(η/((Dim d:ℝ)+1)/2) = ((Dim d:ℝ)*η/2)/((Dim d:ℝ)+1) by ring]
  exact (div_lt_iff₀ hp).mpr (by nlinarith)

def width (h R : ℝ) := ⌈R/h+1⌉₊
def bound (d : ℕ) (h R : ℝ) : ℕ := (2*width h R+1)^Dim d

def nearby (d : ℕ) (h R : ℝ) (x : E d) : Finset (Index d) :=
  Fintype.piFinset (fun j => Finset.Icc (nearest d h x j - (width h R:ℤ)) (nearest d h x j + (width h R:ℤ)))

theorem card_nearby (d : ℕ) (h R : ℝ) (x : E d) : (nearby d h R x).card = bound d h R := by
  unfold nearby bound
  rw [Fintype.card_piFinset]
  have he (a : ℤ) : (a+(width h R:ℤ)+1-(a-(width h R:ℤ))).toNat = 2*width h R+1 := by omega
  simp only [Int.card_Icc,he,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem contains (d : ℕ) {h : ℝ} (hh : 0 < h) (R : ℝ) (x : E d) (a : Index d)
    (ha : dist x (center d h a) ≤ R) : a ∈ nearby d h R x := by
  apply Fintype.mem_piFinset.mpr
  intro j
  have hc : |(basis d).repr x j-h*(a j:ℝ)| ≤ R := by
    have heval := PiLp.norm_apply_le ((basis d).repr (x-center d h a)) j
    rw [LinearIsometryEquiv.norm_map] at heval
    exact (by simpa [PiLp.sub_apply,Real.norm_eq_abs,dist_eq_norm] using heval : _ ≤ ‖x-center d h a‖).trans ha
  have ht : |(a j:ℝ)-(nearest d h x j:ℝ)| ≤ (width h R:ℝ) := by
    apply le_trans _ (Nat.le_ceil (R/h+1))
    have h1 := coordinate_round d hh x j
    obtain ⟨ha1,ha2⟩ := abs_le.mp hc
    obtain ⟨hn1,hn2⟩ := abs_le.mp h1
    apply abs_le.mpr
    constructor
    · rw [show -(R/h+1) = -(R+h)/h by field_simp,div_le_iff₀ hh]
      nlinarith
    · rw [show R/h+1 = (R+h)/h by field_simp,le_div_iff₀ hh]
      nlinarith
  obtain ⟨h1,h2⟩ := abs_le.mp ht
  apply Finset.mem_Icc.mpr
  constructor
  · exact_mod_cast (by linarith : (nearest d h x j:ℝ)-(width h R:ℝ) ≤ (a j:ℝ))
  · exact_mod_cast (by linarith : (a j:ℝ) ≤ (nearest d h x j:ℝ)+(width h R:ℝ))

theorem overlap (d : ℕ) {h : ℝ} (hh : 0 < h) (R : ℝ) (x : E d) (s : Finset (Index d)) :
    (s.filter (fun a => dist x (center d h a) ≤ R)).card ≤ bound d h R := by
  rw [← card_nearby d h R x]
  exact Finset.card_le_card fun a ha => contains d hh R x a (Finset.mem_filter.mp ha).2

theorem open_overlap (d : ℕ) {h : ℝ} (hh : 0 < h) (R : ℝ) :
    ∀ (s : Finset (Index d)) (x : E d), (∀ a ∈ s, x ∈ ball (center d h a) R) → s.card ≤ bound d h R := by
  intro s x hs
  rw [← card_nearby d h R x]
  exact Finset.card_le_card fun a ha => contains d hh R x a (hs a ha).le

end AD470.LatticeCover
