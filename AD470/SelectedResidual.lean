import AD470.FlattenedSystem
import AD470.ChartPullback

noncomputable section
open scoped BigOperators Matrix
namespace AD470.SelectedResidual
open NodeChart CylinderInverse SimplexSampling KernelMinor ChartSubstitution SelectedSymbols ChosenCoordinates
open LaurentSplit ChartPullback MixedSlices PowerSeriesWiener WienerMatrix WienerRing

variable {k : ℕ} {z : Fin (k+1) → ℂ}

def scaledPolynomial (c : Chart z) (R ρ : ℝ) : Poly k →+* Poly k :=
  (diagonalMap k R ρ).comp (chartEquiv c).toRingHom

theorem chart_as_polynomial (c : Chart z) (R ρ : ℝ) (p : Poly k) :
    chartSymbol c R ρ p = mixedPoly (scaledPolynomial c R ρ p) :=
  (DFunLike.congr_fun (positiveChart_toMixed c R ρ) p).symm

theorem scaled_degree (c : Chart z) (R ρ : ℝ) (p : Poly k) :
    (scaledPolynomial c R ρ p).totalDegree ≤ p.totalDegree := by
  let M := Matrix.diagonal (scales k R ρ)
  have hlin : diagonalMap k R ρ = (MvPolynomial.aeval (linearCoordinates M)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro t
      exact ((RationalKernelIdentity.affineSub _ _).commutes t).trans
        ((MvPolynomial.aeval (linearCoordinates M)).commutes t).symm
    · intro i
      simp [diagonalMap,RationalKernelIdentity.affineSub,linearCoordinates,M,Matrix.diagonal_apply,
        apply_ite MvPolynomial.C,ite_mul]
  change (diagonalMap k R ρ (MvPolynomial.aeval (linearCoordinates c.forward) p)).totalDegree ≤ _
  rw [hlin]
  exact (linear_chart_totalDegree_le M _).trans (linear_chart_totalDegree_le c.forward p)

/-- The forward chart costs at most one in the genuine coefficient norm. -/
theorem chart_size (c : Chart z) {R ρ : ℝ} (fit : Fits R ρ) (p : Poly k) :
    size (chartSymbol c R ρ p) ≤ coeffNorm (fun _ => 1) p := by
  rw [← DFunLike.congr_fun (positiveChart_toMixed c R ρ) p]
  change size (toMixed k (positiveChart c R ρ p)) ≤ _
  rw [← pull_polynomial c fit]
  refine (toMixed_norm ..).le.trans ((pull_contractive c fit _).trans ?_)
  change (∑' a, ‖MvPolynomial.coeff a p‖) ≤ _
  classical
  rw [tsum_eq_sum (s := p.support) (fun a ha => by simp [MvPolynomial.not_mem_support_iff.mp ha])]
  simp [coeffNorm,ChartSubstitution.weight]

/-- With the frame from uniform_original_coordinates_with_frame the following
is the exact finite residual on which transverse induction must act. -/
theorem residual_on_chart {s b h j m : ℕ} (c : Chart z) {R ρ : ℝ} (fit : Fits R ρ)
    (A : Matrix (Fin b) (Fin s) (Poly k)) (P : Matrix (Fin s) (Fin h) (Poly k))
    (hA : ∀ i a, (A i a).totalDegree ≤ m) (hP : ∀ i a, (P i a).totalDegree ≤ j)
    (hAP : A*P=0) {D : ℝ} (hp : ∀ i a, coeffNorm (fun _ => 1) (P i a) ≤ D)
    (v : Fin h → Mixed k) (H : Fin s → W (Fin (k+1) →₀ ℕ))
    (hv : (P.map (chartSymbol c R ρ)).mulVec v = toMixed k ∘ H) :
    let B := P.map (chartSymbol c R ρ)
    let Q := residual B v
    let q := truncate j (vectorSlices Q)
    B.mulVec (fun a => posPart (v a)) + Q = toMixed k ∘ H ∧
    SupportedIn (vectorSlices Q) j ∧ extend q = vectorSlices Q ∧
    Equations (matrixSlices m (A.map (chartSymbol c R ρ))) q ∧
    (∑ i, ∑ t : Fin j, size (q t i)) = vectorSize Q ∧
    vectorSize Q ≤ s*D*vectorSize v := by
  have hw (p : Poly k) (n : ℕ) (hd : p.totalDegree ≤ n) :
      InWindow (n+1) (chartSymbol c R ρ p) := by
    rw [chart_as_polynomial]
    exact polynomial_window _ ((scaled_degree c R ρ p).trans hd)
  have hz : A.map (chartSymbol c R ρ) * P.map (chartSymbol c R ρ) = 0 := by
    rw [← Matrix.map_mul,hAP,Matrix.map_zero _ (map_zero _)]
  obtain ⟨he,hs,hd,hq,hn,hb⟩ := residual_descent (A.map (chartSymbol c R ρ)) (P.map (chartSymbol c R ρ))
    v (toMixed k ∘ H) (fun i a => hw _ _ (hA i a)) (fun i a => hw _ _ (hP i a)) hz hv
    (fun n hN i a => mixed_at_negative k (H i) (n,a) hN)
  refine ⟨he,hs,hd,hq,hn,hn.ge.trans (hb.trans ?_)⟩
  calc
    _ ≤ ∑ _i : Fin s, ∑ a, D*size (v a) := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
        ((chart_size c fit (P i a)).trans (hp i a)) (size_nonneg _)
    _ = _ := by simp [← Finset.mul_sum,vectorSize,mul_assoc]

/-- The scaled chart turns the longitudinal equations into the exact matrix
input required in one fewer variable, preserving the norm of retained slices. -/
theorem chart_block_kernel {j m b s : ℕ} (c : Chart z) (R ρ : ℝ)
    (A : Matrix (Fin b) (Fin s) (Poly k)) (hA : ∀ i a, (A i a).totalDegree ≤ m)
    (q : Fin j → Fin s → Transverse k)
    (hq : Equations (matrixSlices m (A.map (chartSymbol c R ρ))) q) :
    let B := FlattenedSystem.block j m (A.map (scaledPolynomial c R ρ))
    (∀ i a, (B i a).totalDegree ≤ m) ∧
    (B.map (ofPolynomial _)).mulVec (FlattenedSystem.packInput q) = 0 := by
  have hd i a : ((A.map (scaledPolynomial c R ρ)) i a).totalDegree ≤ m :=
    (scaled_degree c R ρ _).trans (hA i a)
  have he : (A.map (scaledPolynomial c R ρ)).map mixedPoly = A.map (chartSymbol c R ρ) :=
    Matrix.ext fun i a => (chart_as_polynomial c R ρ (A i a)).symm
  exact ⟨FlattenedSystem.block_degree _ hd,FlattenedSystem.kernel_of_equations _ hd q (he ▸ hq)⟩

/-- The lower-dimensional input is produced from every original kernel section
by the same selected frame and chart. All analytic costs are uniform in A. -/
theorem uniform_residual_descent (k b s h m : ℕ) :
    let j := (k+1)*s^2*m
    let g := (h+1)*j
    let D := (((j+1)^(k+1) : ℕ) : ℝ)
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ 1/2 ∧ 0 ≤ C ∧
      ∀ A : Matrix (Fin b) (Fin s) (Poly k), (∀ i a, (A i a).totalDegree ≤ m) →
      (A.map (algebraMap _ (FractionRing (Poly k)))).rank+(h+1)=s →
      ∃ (β : Grid (k+1) j) (P : Matrix (Fin s) (Fin (h+1)) (Poly k)),
        A*P=0 ∧ (∀ i a, (P i a).totalDegree ≤ j) ∧
        (∀ i a, coeffNorm (fun _ => 1) (P i a) ≤ D) ∧ ∃ l < g+1,
        let c := chooseChart (node (spacing j) β)
        let R := radius g l
        ∃ (fit : Fits R ρ) (L : (Fin s → Mixed k) →ₗ[Mixed k] (Fin (h+1) → Mixed k)),
          ∀ H : Fin s → W (Fin (k+1) →₀ ℕ), (A.map (ofPolynomial _)).mulVec H = 0 →
            let H' := toMixed k ∘ pull c fit ∘ H
            let B := P.map (chartSymbol c R ρ)
            let v := L H'
            let Q := residual B v
            let q := truncate j (vectorSlices Q)
            B.mulVec (fun a => posPart (v a)) + Q = H' ∧
            vectorSize v ≤ C * vectorSize H ∧
            SupportedIn (vectorSlices Q) j ∧ extend q = vectorSlices Q ∧
            Equations (matrixSlices m (A.map (chartSymbol c R ρ))) q ∧
            (∑ i, ∑ t : Fin j, size (q t i)) = vectorSize Q ∧
            vectorSize Q ≤ s*D*C*vectorSize H ∧
            let A' := FlattenedSystem.block j m (A.map (scaledPolynomial c R ρ))
            let w := FlattenedSystem.packInput q
            (∀ i a, (A' i a).totalDegree ≤ m) ∧ (A'.map (ofPolynomial _)).mulVec w = 0 ∧
            vectorSize w = vectorSize Q := by
  dsimp only
  obtain ⟨ρ,C,hρ,hρ',hC,hs⟩ := uniform_original_coordinates_with_frame k b s h m
  refine ⟨ρ,C,hρ,hρ',hC,?_⟩
  intro A hA hrank
  obtain ⟨β,P,hAP,hd,hp,l,hl,fit,L,hL⟩ := hs A hA hrank
  refine ⟨β,P,hAP,hd,hp,l,hl,fit,L,?_⟩
  intro H hH
  obtain ⟨he,hn⟩ := hL H hH
  obtain ⟨hid,hsupp,hrec,heq,hsum,hb⟩ :=
    residual_on_chart _ fit A P hA hd hAP hp _ (pull _ fit ∘ H) he
  obtain ⟨hdeg,hkernel⟩ := chart_block_kernel _ _ _ A hA _ heq
  exact ⟨hid,hn,hsupp,hrec,heq,hsum,hb.trans (by rw [mul_assoc _ C]; gcongr),
    hdeg,hkernel,(FlattenedSystem.packInput_size _).trans hsum⟩

end AD470.SelectedResidual
