import AD470.GaussianDivision
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The degree-n Drury–Arveson squared norm is the polynomial Gaussian
squared norm divided by n!. All constants below are chosen before the grade. -/
noncomputable section
open MvPolynomial
open scoped BigOperators
namespace AD470.DAGrade
variable {d : ℕ}

def sq (n : ℕ) (f : Poly d) : ℝ := fockSq f / (n.factorial : ℝ)

def backward (n : ℕ) (i : Fin d) (f : Poly d) : Poly d :=
  (((n:ℂ)+1)⁻¹) • pderiv i f

def Graded (I : Ideal (Poly d)) := ∀ f ∈ I, ∀ n, homogeneousComponent n f ∈ I

theorem fock_smul (a : ℂ) (f : Poly d) : fockSq (a • f) = Complex.normSq a * fockSq f := by
  classical
  by_cases ha : a=0
  · simp [ha]
  · rw [fockSq, fockSq, support_smul_eq ha, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [coeff_smul,smul_eq_mul,Complex.normSq_mul]
    ring

theorem component_le (n : ℕ) (f : Poly d) : fockSq (homogeneousComponent n f) ≤ fockSq f := by
  classical
  let q := homogeneousComponent n f
  have his (a : Fin d →₀ ℕ) (ha : a ∈ q.support) : a.degree = n := by
    by_contra hn
    exact mem_support_iff.mp ha (by simp [q,coeff_homogeneousComponent,hn])
  have hsub : q.support ⊆ f.support := by
    intro a ha
    apply mem_support_iff.mpr
    simpa [q,coeff_homogeneousComponent,his a ha] using mem_support_iff.mp ha
  calc
    _ = ∑ a ∈ q.support, factorialWeight a * Complex.normSq (f.coeff a) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [coeff_homogeneousComponent,if_pos (his a ha)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun a _ _ => mul_nonneg (factorialWeight_nonneg a) (Complex.normSq_nonneg _))

/-- A polynomial witness for the degree-n distance of ∂ᵢF to the original ideal. -/
theorem gaussian_distance (I : Ideal (Poly d)) (hI : Graded I) (hdiv : gaussianDivision d I) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (i : Fin d) (F : Poly d), F ∈ I → F.IsHomogeneous (n+1) →
      ∃ G : Poly d, G ∈ I ∧ G.IsHomogeneous n ∧ fockSq (pderiv i F-G) ≤ K * fockSq F := by
  classical
  obtain ⟨D,K,hK,⟨s,p,deg,hp⟩,hdiv⟩ := hdiv
  refine ⟨K,hK,?_⟩
  intro n i F hFI hF
  obtain ⟨c,_,hc,hcost⟩ := hdiv s p deg hp (n+1) F hFI hF
  let h := (jet p c).coeff (Finsupp.single i 1)
  have hmem (l : Fin s) : p l ∈ I :=
    ((hp.2.2 (p l)).mp (Submodule.subset_span (Set.mem_range_self l))).1
  have hm : pderiv i F-h ∈ I := hc ▸ derivative_mod_ideal i I p c hmem
  let G := homogeneousComponent n (pderiv i F-h)
  refine ⟨G,hI _ hm n,homogeneousComponent_isHomogeneous ..,?_⟩
  have hd : (pderiv i F).IsHomogeneous n := by simpa using (hF.pderiv (i := i))
  have he : pderiv i F-G = homogeneousComponent n h := by
    simp [G,map_sub,homogeneousComponent_of_mem (m := n) hd]
  rw [he]
  exact (component_le n h).trans ((by rw [show h = _ from first_jet i p c]; exact first_jet_le i p c :
    fockSq h ≤ jointSq (jet p c)).trans hcost)

/-- Exact Drury–Arveson normalization of the constrained backward shift.
K is the squared division constant. The squared defect loses one factor n+1. -/
theorem backward_distance (I : Ideal (Poly d)) (hI : Graded I) (hdiv : gaussianDivision d I) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (i : Fin d) (F : Poly d), F ∈ I → F.IsHomogeneous (n+1) →
      ∃ G : Poly d, G ∈ I ∧ G.IsHomogeneous n ∧
        sq n (backward n i F-G) ≤ K / ((n:ℝ)+1) * sq (n+1) F := by
  obtain ⟨K,hK,h⟩ := gaussian_distance I hI hdiv
  refine ⟨K,hK,?_⟩
  intro n i F hFI hF
  obtain ⟨g,hg,hh,hb⟩ := h n i F hFI hF
  let c : ℂ := ((n:ℂ)+1)⁻¹
  refine ⟨c • g, (I.restrictScalars ℂ).smul_mem c hg, (homogeneousSubmodule (Fin d) ℂ n).smul_mem c hh,?_⟩
  change sq n (c • pderiv i F - c • g) ≤ _
  rw [← smul_sub, sq, fock_smul,sq,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  have hn : (0:ℝ) < n+1 := by positivity
  have hf : (0:ℝ) < n.factorial := by positivity
  have hc : Complex.normSq c = ((n:ℝ)+1)⁻¹^2 := by
    rw [show c = (((n:ℝ)+1)⁻¹:ℝ) from by simp [c], Complex.normSq_ofReal]
    ring
  rw [hc]
  calc
    _ ≤ (((n:ℝ)+1)⁻¹^2 * (K * fockSq F)) / n.factorial :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (sq_nonneg _)) hf.le
    _ = _ := by field_simp [hn.ne',hf.ne'] <;> ring <;> simp

end AD470.DAGrade
