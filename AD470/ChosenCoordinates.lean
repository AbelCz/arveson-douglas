import AD470.SelectedSymbols
import AD470.PowerSeriesWiener
import AD470.WienerMatrix

noncomputable section
open scoped BigOperators Matrix
namespace AD470.ChosenCoordinates
open CylinderInverse PolynomialSymbol SelectedSymbols NodeChart PowerSeriesWiener
open ChartSubstitution SimplexSampling KernelMinor SelectedCylinder
open WienerRing WienerConvolution WienerMatrix

def scales (k : ℕ) (R ρ : ℝ) : Fin (k+1) → ℂ := Fin.cons (R : ℂ) (fun _ => (ρ : ℂ))

theorem amplitude_single {k : ℕ} (R ρ : ℝ) (i : Fin (k+1)) :
    amplitude R ρ (Finsupp.single i 1) = scales k R ρ i := by
  classical
  have h0 (j : Fin k) : (0 : Fin (k+1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [amplitude,scales,Finsupp.single_apply,Fin.succ_ne_zero,h0]
  · simp [amplitude,scales,Finsupp.single_apply,Fin.succ_ne_zero,h0]

def diagonalMap (k : ℕ) (R ρ : ℝ) :=
  (RationalKernelIdentity.affineSub (0 : Fin (k+1) → ℂ) (scales k R ρ)).toRingHom

theorem mixed_scaled (k : ℕ) (R ρ : ℝ) :
    (toMixed k).comp ((ofPolynomial _).comp (diagonalMap k R ρ)) = symbolHom R ρ := by
  apply MvPolynomial.ringHom_ext
  · intro z
    change toMixed k (ofPolynomial _ (RationalKernelIdentity.affineSub _ _ (MvPolynomial.C z))) = _
    rw [show RationalKernelIdentity.affineSub (0 : Fin (k+1) → ℂ) (scales k R ρ) (MvPolynomial.C z) = MvPolynomial.C z from (RationalKernelIdentity.affineSub _ _).commutes z]
    simp only [MvPolynomial.C_apply]
    rw [toMixed_ofPolynomial_monomial,symbolHom_monomial]
    simp [amplitude]
    rfl
  · intro i
    change toMixed k (ofPolynomial _ (RationalKernelIdentity.affineSub _ _ (MvPolynomial.X i))) = _
    simp only [RationalKernelIdentity.affineSub,MvPolynomial.aeval_X,Pi.zero_apply,map_zero,zero_add,
      MvPolynomial.C_mul_X_eq_monomial]
    rw [toMixed_ofPolynomial_monomial,show (MvPolynomial.X i : Poly k) =
      MvPolynomial.monomial (Finsupp.single i 1) 1 from rfl,symbolHom_monomial,amplitude_single,one_mul]
    rfl

def positiveChart {k : ℕ} {z : Fin (k+1) → ℂ} (c : Chart z) (R ρ : ℝ) :
    Poly k →+* W (Fin (k+1) →₀ ℕ) :=
  (ofPolynomial _).comp ((diagonalMap k R ρ).comp (chartEquiv c).toRingHom)

theorem positiveChart_injective {k : ℕ} {z : Fin (k+1) → ℂ} (c : Chart z)
    {R ρ : ℝ} (hr : 0 < R) (ht : 0 < ρ) : Function.Injective (positiveChart c R ρ) := by
  apply (ofPolynomial_injective _).comp
  apply (RationalKernelIdentity.affineSub_injective _ _ ?_).comp (chartEquiv c).injective
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [scales] using hr.ne'
  · simpa [scales] using ht.ne'

theorem positiveChart_toMixed {k : ℕ} {z : Fin (k+1) → ℂ} (c : Chart z) (R ρ : ℝ) :
    (toMixed k).comp (positiveChart c R ρ) = chartSymbol c R ρ := by
  exact congrArg (fun f => RingHom.comp f (chartEquiv c).toRingHom) (mixed_scaled k R ρ)

theorem reconstruct_on_chart {k b s h : ℕ} {z : Fin (k+1) → ℂ} (c : Chart z)
    (A : Matrix (Fin b) (Fin s) (Poly k)) (P : Matrix (Fin s) (Fin (h+1)) (Poly k))
    (rows : Fin (h+1) ↪ Fin s) (hAP : A*P=0) (hdet : (P.submatrix rows id).det ≠ 0)
    (hrank : (A.map (algebraMap _ (FractionRing (Poly k)))).rank+(h+1)=s)
    {R ρ : ℝ} (hr : 0 < R) (ht : 0 < ρ) (u : W (MixedIndex k))
    (hu : u*((P.map (chartSymbol c R ρ)).submatrix rows id).det=1)
    (H : Fin s → W (Fin (k+1) →₀ ℕ)) (hH : (A.map (positiveChart c R ρ)).mulVec H = 0) :
    let B := P.map (chartSymbol c R ρ)
    B.mulVec (coordinates B rows u (toMixed k ∘ H)) = toMixed k ∘ H := by
  let J := selector (Poly k) rows
  let φ := positiveChart c R ρ
  have hp : (P.map φ).map (toMixed k) = P.map (chartSymbol c R ρ) := by
    apply Matrix.ext
    intro i j
    exact DFunLike.congr_fun (positiveChart_toMixed c R ρ) (P i j)
  have hj : (J.map φ).map (toMixed k) = selector (W (MixedIndex k)) rows := by simp [J]
  have hjp : (J*P).det ≠ 0 := by simpa [J] using hdet
  have hh := reconstruct_polynomial_kernel A P J hAP hjp hrank φ (positiveChart_injective c hr ht)
    H hH u (by rwa [hj,hp,select_mul])
  rw [hj,hp,select_mul,select_mulVec] at hh
  simpa only [coordinates,LinearMap.smul_apply,LinearMap.comp_apply,Matrix.mulVecLin_apply,select_mulVec]
    using hh

/-- A fixed bounded linear coefficient map is available for every positive
kernel section on the chosen chart. Radius and operator bound precede A. -/
theorem uniform_cylinder_coordinates_with_frame (k b s h m : ℕ) :
    let j := (k+1)*s^2*m
    let g := (h+1)*j
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ 1/2 ∧
      ∀ A : Matrix (Fin b) (Fin s) (Poly k), (∀ i a, (A i a).totalDegree ≤ m) →
      (A.map (algebraMap _ (FractionRing (Poly k)))).rank+(h+1)=s →
      ∃ (β : Grid (k+1) j) (P : Matrix (Fin s) (Fin (h+1)) (Poly k)),
        A*P=0 ∧ (∀ i a, (P i a).totalDegree ≤ j) ∧
        (∀ i a, coeffNorm (fun _ => 1) (P i a) ≤ (((j+1)^(k+1) : ℕ) : ℝ)) ∧ ∃ l < g+1,
        let c := chooseChart (node (spacing j) β)
        let R := radius g l
        ∃ L : (Fin s → W (MixedIndex k)) →ₗ[W (MixedIndex k)] (Fin (h+1) → W (MixedIndex k)),
          ∀ H : Fin s → W (Fin (k+1) →₀ ℕ), (A.map (positiveChart c R ρ)).mulVec H = 0 →
            (P.map (chartSymbol c R ρ)).mulVec (L (toMixed k ∘ H)) = toMixed k ∘ H ∧
            vectorSize (L (toMixed k ∘ H)) ≤ C * vectorSize H := by
  dsimp only
  let j := (k+1)*s^2*m
  let g := (h+1)*j
  let D := (((j+1)^(k+1) : ℕ) : ℝ)
  let U := (2:ℝ)^j * D
  have hU : 0 ≤ U := by dsimp [U,D]; positivity
  obtain ⟨ρ,η,K,hρ,hρ',hη,hs⟩ := uniform_frame_unit k b s h m
  refine ⟨ρ,(h+1)*(max 0 K)*(h.factorial*U^h),hρ,hρ',?_⟩
  intro A hA hrank
  obtain ⟨β,P,S,hP,hAP,hunit,hminor,l,hl,u,hu,hun⟩ := hs A hA hrank
  let c := chooseChart (node (spacing j) β)
  let R := radius g l
  have hR : 0 < R := by linarith [(radius_range hl).1]
  have hR' : R ≤ 1 := by linarith [(radius_range hl).2]
  have hdeg i a : (P i a).totalDegree ≤ j := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp (hP i a)
  have hcoeff i a : coeffNorm (fun _ => 1) (P i a) ≤ D := by
    apply normalized_coeffNorm ⟨P i a,hP i a⟩
    rw [← hunit a]
    apply Finset.single_le_sum (fun t _ => ?_) (Finset.mem_univ i)
    rw [← norm_weightedCoeff_sq]
    exact sq_nonneg _
  have hbound i a : size (chartSymbol c R ρ (P i a)) ≤ U := by
    refine (symbolHom_norm_le _ hR.le hR' hρ.le (by linarith)).trans ?_
    have h := linear_chart_degree_bound c.forward (by norm_num : (1:ℝ) ≤ 2) c.forward_row _ (hdeg i a)
    simpa only [coeffNorm,ChartSubstitution.weight,one_pow,Finset.prod_const_one,mul_one] using
      h.trans (mul_le_mul_of_nonneg_left (hcoeff i a) (by positivity))
  let rows := (SamplingMinor.rows S).toEmbedding
  have hdet : (P.submatrix rows id).det ≠ 0 := by
    intro hz
    have hz' : minor P S = 0 := hz
    rw [hz',map_zero,norm_zero] at hminor
    exact (not_le_of_gt hη) hminor
  refine ⟨β,P,hAP,hdeg,hcoeff,l,hl,coordinates (P.map (chartSymbol c R ρ)) rows u,?_⟩
  intro H hH
  refine ⟨reconstruct_on_chart c A P rows hAP hdet hrank hR hρ u hu H hH,?_⟩
  have he := coords_bound (P.map (chartSymbol c R ρ)) rows u U (max 0 K) hU (le_max_left ..)
    hbound (hun.trans (le_max_right ..)) (toMixed k ∘ H)
  simpa only [vectorSize,Function.comp_apply,size,toMixed_norm] using he

theorem uniform_cylinder_coordinates (k b s h m : ℕ) :
    let j := (k+1)*s^2*m
    let g := (h+1)*j
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ 1/2 ∧
      ∀ A : Matrix (Fin b) (Fin s) (Poly k), (∀ i a, (A i a).totalDegree ≤ m) →
      (A.map (algebraMap _ (FractionRing (Poly k)))).rank+(h+1)=s →
      ∃ (β : Grid (k+1) j) (P : Matrix (Fin s) (Fin (h+1)) (Poly k)),
        A*P=0 ∧ (∀ i a, (P i a).totalDegree ≤ j) ∧ ∃ l < g+1,
        let c := chooseChart (node (spacing j) β)
        let R := radius g l
        ∃ L : (Fin s → W (MixedIndex k)) →ₗ[W (MixedIndex k)] (Fin (h+1) → W (MixedIndex k)),
          ∀ H : Fin s → W (Fin (k+1) →₀ ℕ), (A.map (positiveChart c R ρ)).mulVec H = 0 →
            (P.map (chartSymbol c R ρ)).mulVec (L (toMixed k ∘ H)) = toMixed k ∘ H ∧
            vectorSize (L (toMixed k ∘ H)) ≤ C * vectorSize H := by
  dsimp only
  obtain ⟨ρ,C,hr,hr',hs⟩ := uniform_cylinder_coordinates_with_frame k b s h m
  refine ⟨ρ,C,hr,hr',?_⟩
  intro A hA hrank
  obtain ⟨β,P,hAP,hdeg,_,rest⟩ := hs A hA hrank
  exact ⟨β,P,hAP,hdeg,rest⟩

end AD470.ChosenCoordinates
