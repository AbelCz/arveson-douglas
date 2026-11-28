import AD470.NodeChart
import AD470.CylinderInverse
import AD470.ChartSubstitution

/-! A uniform inverse for the minor selected from an actual polynomial
kernel matrix. The constants are chosen before the input matrix. -/

noncomputable section
namespace AD470.SelectedCylinder
open SimplexSampling KernelMinor ChartSubstitution NodeChart
open WienerConvolution WienerNeumann CylinderInverse
open scoped BigOperators Matrix

theorem support_card_le {k j : ℕ} (p : Polys k j) :
    p.val.support.card ≤ (j+1)^k := by
  classical
  have hbound (a : ↥p.val.support) (i : Fin k) : a.val i ≤ j := by
    have ht := (MvPolynomial.le_totalDegree a.property).trans
      ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp p.property)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at ht
    exact (Finset.single_le_sum (fun t _ => Nat.zero_le (a.val t)) (Finset.mem_univ i)).trans ht
  let e (a : ↥p.val.support) (i : Fin k) : Fin (j+1) := ⟨a.val i, Nat.lt_succ_of_le (hbound a i)⟩
  have he : Function.Injective e := by
    intro x y hxy
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun hxy i)
  simpa using Fintype.card_le_of_injective e he

/-- Factorial normalization bounds the ordinary coefficient sum with a size
depending only on the degree and the number of variables. -/
theorem normalized_coeffNorm {k j : ℕ} (p : Polys k j) (hn : factorialNormSq p ≤ 1) :
    coeffNorm (fun _ => 1) p.val ≤ ((j+1)^k : ℕ) := by
  rw [factorialNormSq_eq_support] at hn
  have hcoeff (a) (ha : a ∈ p.val.support) : ‖p.val.coeff a‖ ≤ 1 := by
    have hw : (1 : ℝ) ≤ ∏ i, ((a i).factorial : ℝ) := by
      exact_mod_cast show 1 ≤ ∏ i, (a i).factorial from Finset.prod_pos (fun i _ => Nat.factorial_pos _)
    have hsum := Finset.single_le_sum (s := p.val.support)
      (f := fun α => (∏ i, ((α i).factorial : ℝ)) * ‖p.val.coeff α‖ ^ 2)
      (fun _ _ => by positivity) ha
    have hs : (∏ i, ((a i).factorial : ℝ)) * ‖p.val.coeff a‖ ^ 2 ≤ 1 := hsum.trans hn
    have hsq : ‖p.val.coeff a‖ ^ 2 ≤ 1 := (le_mul_of_one_le_left (sq_nonneg _) hw).trans hs
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  calc
    _ = ∑ a ∈ p.val.support, ‖p.val.coeff a‖ := by simp [coeffNorm,ChartSubstitution.weight]
    _ ≤ ∑ _a ∈ p.val.support, (1 : ℝ) := Finset.sum_le_sum hcoeff
    _ ≤ _ := by simpa using (Nat.cast_le (α := ℝ)).mpr (support_card_le p)

private theorem norm_neg {k : ℕ} (p : MvPolynomial (Fin k) ℂ) :
    coeffNorm (fun _ => 1) (-p) = coeffNorm (fun _ => 1) p := by
  simp [coeffNorm, MvPolynomial.support_neg]

/-- The Leibniz determinant gives a coefficient bound for square submatrices. -/
theorem determinant_coeffNorm {k h : ℕ} (B : Matrix (Fin h) (Fin h) (MvPolynomial (Fin k) ℂ))
    (U : ℝ) (hb : ∀ i j, coeffNorm (fun _ => 1) (B i j) ≤ U) :
    coeffNorm (fun _ => 1) B.det ≤ (Fintype.card (Equiv.Perm (Fin h)) : ℝ) * U ^ h := by
  classical
  rw [Matrix.det_apply]
  refine (coeffNorm_sum_le (fun _ => zero_le_one) _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin h), U^h := by
      apply Finset.sum_le_sum
      intro π _
      have h := (coeffNorm_prod_le (fun _ => zero_le_one)
        Finset.univ (fun i => B (π i) i)).trans <|
        Finset.prod_le_prod (fun _ _ => coeffNorm_nonneg (fun _ => zero_le_one) _) (fun i _ => hb _ _)
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;>
        simpa [hs,Units.smul_def,norm_neg] using h
    _ = _ := by simp

/-- The polynomial determinant expressed in the chart of the selected node. -/
def chartedMinor {k j s h : ℕ} (β : Grid (k+1) j)
    (P : Matrix (Fin s) (Fin h) (Poly k)) (S : SamplingMinor.RowSet s h) : Poly k :=
  MvPolynomial.aeval (linearCoordinates (chooseChart (node (spacing j) β)).forward) (minor P S)

private theorem axis_value {k j s h : ℕ} (β : Grid (k+1) j)
    (P : Matrix (Fin s) (Fin h) (Poly k)) (S : SamplingMinor.RowSet s h) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1/8 ∧
      MvPolynomial.eval (Fin.cons (t:ℂ) 0) (chartedMinor β P S) =
      MvPolynomial.eval (node (spacing j) β) (minor P S) := by
  obtain ⟨t,ht,ht',he⟩ := simplex_axis_real β
  refine ⟨t,ht,ht',?_⟩
  let c := chooseChart (node (spacing j) β)
  have hvec : Fin.cons (α := fun _ : Fin (k+1) => ℂ) (t:ℂ) 0 =
      Pi.single 0 c.axisPoint := by
    rw [show c.axisPoint = (t:ℂ) from he]
    funext i
    refine Fin.cases ?_ (fun l => ?_) i <;> simp [Pi.single_apply,Fin.succ_ne_zero]
  rw [chartedMinor,linear_chart_eval, hvec]
  exact congrArg (fun v => MvPolynomial.eval v (minor P S)) c.at_axis

/-- The determinant selected from A itself has a norm-controlled inverse in the
mixed Wiener algebra. The transverse radius and both bounds are uniform in A. -/
theorem uniform_selected_inverse (k b s h m : ℕ) :
    let j := (k+1)*s^2*m
    let g := (h+1)*j
    ∃ (ρ η K : ℝ), 0 < ρ ∧ ρ ≤ 1/2 ∧ 0 < η ∧
      ∀ A : Matrix (Fin b) (Fin s) (Poly k), (∀ i a, (A i a).totalDegree ≤ m) →
      (A.map (algebraMap _ (FractionRing (Poly k)))).rank + (h+1) = s →
      ∃ (β : Grid (k+1) j) (P : Matrix (Fin s) (Fin (h+1)) (Poly k))
        (S : SamplingMinor.RowSet s (h+1)) (hP : ∀ i a, P i a ∈ Polys (k+1) j),
        A * P = 0 ∧ (∀ a, (∑ i, factorialNormSq ⟨P i a, hP i a⟩) = 1) ∧
        η ≤ ‖MvPolynomial.eval (node (spacing j) β) (minor P S)‖ ∧
        ∃ l < g+1, ∃ v : MixedIndex k → ℂ, AbsolutelySummable v ∧
        convolution (scaleTransverse (symbol (radius g l) (chartedMinor β P S)) ρ) v = delta ∧
        convolution v (scaleTransverse (symbol (radius g l) (chartedMinor β P S)) ρ) = delta ∧
        normOne v ≤ K := by
  classical
  dsimp only
  let j := (k+1)*s^2*m
  let g := (h+1)*j
  let U := (((j+1)^(k+1) : ℕ) : ℝ)
  let B := 2^g * ((Fintype.card (Equiv.Perm (Fin (h+1))) : ℝ) * U^(h+1))
  have hB : 0 ≤ B := by dsimp [B,U]; positivity
  obtain ⟨η,hη,hselect⟩ := uniform_kernel_minor k b s h m
  obtain ⟨ρ,hρ,hρ',hinv⟩ := uniform_polynomial_cylinder k g η B hη hB
  refine ⟨ρ,η,2*(η⁻¹*(1+(gap g)⁻¹)^g),hρ,hρ',hη,?_⟩
  intro A hA hr
  obtain ⟨β,P,S,hP,hker,hunit,hminor⟩ := hselect A hA hr
  have hdeg : (minor P S).totalDegree ≤ g := by
    simpa [minor,g] using AdjugateFrame.det_totalDegree_le (P.submatrix (SamplingMinor.rows S) id) j
      (fun i a => (MvPolynomial.mem_restrictTotalDegree _ _ _).mp (hP _ _))
  let c := chooseChart (node (spacing j) β)
  have hdet := (linear_chart_totalDegree_le c.forward (minor P S)).trans hdeg
  have hc (i a) : coeffNorm (fun _ => 1) (P i a) ≤ U := by
    apply normalized_coeffNorm ⟨P i a,hP i a⟩
    rw [← hunit a]
    apply Finset.single_le_sum (fun r _ => ?_) (Finset.mem_univ i)
    rw [← norm_weightedCoeff_sq]
    exact sq_nonneg _
  have hnorm : coeffNorm (fun _ => 1) (chartedMinor β P S) ≤ B := by
    refine (linear_chart_degree_bound c.forward (by norm_num : (1:ℝ) ≤ 2)
      c.forward_row _ hdeg).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact determinant_coeffNorm _ U (fun i a => hc _ _)
  have hsum : ∑ a ∈ (chartedMinor β P S).support, ‖(chartedMinor β P S).coeff a‖ ≤ B := by
    simpa [coeffNorm,ChartSubstitution.weight] using hnorm
  obtain ⟨t,ht,ht',heval⟩ := axis_value β P S
  refine ⟨β,P,S,hP,hker,hunit,hminor,?_⟩
  exact hinv _ hdet hsum t ht ht' (heval ▸ hminor)

#print axioms normalized_coeffNorm
#print axioms determinant_coeffNorm
#print axioms uniform_selected_inverse
end AD470.SelectedCylinder
