import AD470.ChosenCoordinates
import AD470.WienerSubstitution

/-! Transport of a positive Wiener vector from its original unit polydisk to
the scaled coordinates on the cylinder chosen from its polynomial matrix. -/

noncomputable section
open scoped BigOperators Matrix
namespace AD470.ChartPullback
open ChartSubstitution ChosenCoordinates CylinderInverse KernelMinor NodeChart
open PowerSeriesWiener SelectedCylinder SelectedSymbols SimplexSampling
open WienerConvolution WienerMatrix WienerRing WienerSubstitution

structure Fits (R ρ : ℝ) : Prop where
  longitudinal : 0 ≤ R
  transverse : 0 ≤ ρ
  sum_le_one : R+ρ ≤ 1

variable {k : ℕ} {z : Fin (k+1) → ℂ}

/-- The i-th coordinate of the polynomial map v ↦ M·diag(R,ρ,…,ρ)·v. -/
def scaledCoordinates (c : Chart z) (R ρ : ℝ) (i : Fin (k+1)) : Poly k :=
  diagonalMap k R ρ (linearCoordinates c.forward i)

private theorem scaledCoordinates_bound (c : Chart z) {R ρ : ℝ} (h : Fits R ρ)
    (i : Fin (k+1)) : coeffNorm (fun _ => 1) (scaledCoordinates c R ρ i) ≤ 1 := by
  let r := Fin.cons (α := fun _ => ℝ) R (fun _ : Fin k => ρ)
  have hr : ∀ i, 0 ≤ r i := Fin.cases h.longitudinal (fun _ => h.transverse)
  have hs (t : Fin (k+1)) : ‖scales k R ρ t‖ = r t := by
    refine Fin.cases ?_ (fun j => ?_) t <;>
      simp [scales,r,Complex.norm_real,Real.norm_of_nonneg,h.longitudinal,h.transverse]
  let d (a : Fin (k+1)) : Poly k :=
    MvPolynomial.C ((0 : Fin (k+1) → ℂ) a) + MvPolynomial.C (scales k R ρ a) * MvPolynomial.X a
  have hd (a : Fin (k+1)) : coeffNorm (fun _ => 1) (d a) ≤ r a := by
    simpa only [d,Pi.zero_apply,map_zero,zero_add,coeffNorm_C,coeffNorm_X,hs,mul_one] using
      coeffNorm_mul_le (r := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
        (MvPolynomial.C (scales k R ρ a)) (MvPolynomial.X a)
  exact (coeffNorm_substitute_le (fun _ => zero_le_one) r d hd _).trans
    ((linear_coordinate_bound hr c.forward i).trans ((c.scaled_forward h.longitudinal h.transverse i).trans h.sum_le_one))

/-- The concrete homomorphism acting on unreduced, positive Wiener inputs. -/
def pull (c : Chart z) {R ρ : ℝ} (h : Fits R ρ) :
    Positive (Fin (k+1)) →+* Positive (Fin (k+1)) :=
  hom (scaledCoordinates c R ρ) (scaledCoordinates_bound c h)

theorem pull_polynomial (c : Chart z) {R ρ : ℝ} (h : Fits R ρ) (p : Poly k) :
    pull c h (ofPolynomial _ p) = positiveChart c R ρ p := by
  rw [pull,hom_polynomial]
  apply congrArg (ofPolynomial _)
  exact (MvPolynomial.aeval_bind₁ _ (linearCoordinates c.forward) p).symm

theorem pull_contractive (c : Chart z) {R ρ : ℝ} (h : Fits R ρ) (H : Positive (Fin (k+1))) :
    size (pull c h H) ≤ size H := hom_contractive _ _ _

theorem pull_kernel {b s : ℕ} (c : Chart z) {R ρ : ℝ} (h : Fits R ρ)
    (A : Matrix (Fin b) (Fin s) (Poly k)) (H : Fin s → Positive (Fin (k+1)))
    (hH : (A.map (ofPolynomial _)).mulVec H = 0) :
    (A.map (positiveChart c R ρ)).mulVec (pull c h ∘ H) = 0 := by
  funext i
  have he := (pull c h).map_mulVec (A.map (ofPolynomial _)) H i
  have hm : (A.map (ofPolynomial _)).map (pull c h) = A.map (positiveChart c R ρ) :=
    Matrix.ext fun t j => pull_polynomial c h (A t j)
  rw [hH,Pi.zero_apply,map_zero,hm] at he
  exact he.symm

/-- For every original polynomial matrix of the specified rank, one frame,
chart, and mixed-linear reconstruction map work for every original positive
kernel vector, with its norm measured before any change of variables. -/
theorem uniform_original_coordinates_with_frame (k b s h m : ℕ) :
    let j := (k+1)*s^2*m
    let g := (h+1)*j
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ 1/2 ∧ 0 ≤ C ∧
      ∀ A : Matrix (Fin b) (Fin s) (Poly k), (∀ i a, (A i a).totalDegree ≤ m) →
      (A.map (algebraMap _ (FractionRing (Poly k)))).rank+(h+1)=s →
      ∃ (β : Grid (k+1) j) (P : Matrix (Fin s) (Fin (h+1)) (Poly k)),
        A*P=0 ∧ (∀ i a, (P i a).totalDegree ≤ j) ∧
        (∀ i a, coeffNorm (fun _ => 1) (P i a) ≤ (((j+1)^(k+1) : ℕ) : ℝ)) ∧ ∃ l < g+1,
        let c := chooseChart (node (spacing j) β)
        let R := radius g l
        ∃ (fit : Fits R ρ)
          (L : (Fin s → W (MixedIndex k)) →ₗ[W (MixedIndex k)] (Fin (h+1) → W (MixedIndex k))),
          ∀ H : Fin s → Positive (Fin (k+1)), (A.map (ofPolynomial _)).mulVec H = 0 →
            let H' := toMixed k ∘ pull c fit ∘ H
            (P.map (chartSymbol c R ρ)).mulVec (L H') = H' ∧
              vectorSize (L H') ≤ C * vectorSize H := by
  dsimp only
  obtain ⟨ρ,C,hρ,hρ',hs⟩ := uniform_cylinder_coordinates_with_frame k b s h m
  refine ⟨ρ,max 0 C,hρ,hρ',le_max_left ..,?_⟩
  intro A hA hrank
  obtain ⟨β,P,hAP,hdeg,hcoeff,l,hl,L,hL⟩ := hs A hA hrank
  let c := chooseChart (node (spacing ((k+1)*s^2*m)) β)
  let R := radius ((h+1)*((k+1)*s^2*m)) l
  have hr := radius_range hl
  have fit : Fits R ρ := ⟨by dsimp [R]; linarith [hr.1], hρ.le, by dsimp [R]; linarith [hr.2]⟩
  refine ⟨β,P,hAP,hdeg,hcoeff,l,hl,fit,L,?_⟩
  intro H hH
  obtain ⟨he,hn⟩ := hL (pull c fit ∘ H) (pull_kernel c fit A H hH)
  refine ⟨he,hn.trans ?_⟩
  apply mul_le_mul (le_max_right ..) _ (Finset.sum_nonneg (fun i _ => size_nonneg _)) (le_max_left ..)
  exact Finset.sum_le_sum fun i _ => pull_contractive c fit (H i)

theorem uniform_original_coordinates (k b s h m : ℕ) :
    let j := (k+1)*s^2*m
    let g := (h+1)*j
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ 1/2 ∧ 0 ≤ C ∧
      ∀ A : Matrix (Fin b) (Fin s) (Poly k), (∀ i a, (A i a).totalDegree ≤ m) →
      (A.map (algebraMap _ (FractionRing (Poly k)))).rank+(h+1)=s →
      ∃ (β : Grid (k+1) j) (P : Matrix (Fin s) (Fin (h+1)) (Poly k)),
        A*P=0 ∧ (∀ i a, (P i a).totalDegree ≤ j) ∧ ∃ l < g+1,
        let c := chooseChart (node (spacing j) β)
        let R := radius g l
        ∃ (fit : Fits R ρ)
          (L : (Fin s → W (MixedIndex k)) →ₗ[W (MixedIndex k)] (Fin (h+1) → W (MixedIndex k))),
          ∀ H : Fin s → Positive (Fin (k+1)), (A.map (ofPolynomial _)).mulVec H = 0 →
            let H' := toMixed k ∘ pull c fit ∘ H
            (P.map (chartSymbol c R ρ)).mulVec (L H') = H' ∧
              vectorSize (L H') ≤ C * vectorSize H := by
  dsimp only
  obtain ⟨ρ,C,hρ,hρ',hC,hs⟩ := uniform_original_coordinates_with_frame k b s h m
  refine ⟨ρ,C,hρ,hρ',hC,?_⟩
  intro A hA hrank
  obtain ⟨β,P,hAP,hdeg,_,rest⟩ := hs A hA hrank
  exact ⟨β,P,hAP,hdeg,rest⟩

end AD470.ChartPullback
