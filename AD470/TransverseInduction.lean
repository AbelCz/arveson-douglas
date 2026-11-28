import AD470.InductionMaps
import AD470.FrameParameters
import AD470.FrameJoin
import AD470.DecodeTaylor
import AD470.ScaledFrame

noncomputable section
open scoped BigOperators Matrix
namespace AD470.TransverseInduction
open LocalKernel PowerSeriesWiener WienerRing ChartSubstitution SelectedResidual
open MixedSlices InductionMaps FrameParameters SimplexSampling KernelMinor
open LaurentSplit SelectedSymbols ChartPullback

private theorem polynomial_size {k : ℕ} (p : Poly k) :
    WienerMatrix.size (ofPolynomial _ p) = coeffNorm (fun _ => 1) p := by
  classical
  change (∑' a, ‖MvPolynomial.coeff a p‖) = _
  rw [tsum_eq_sum (s := p.support) (fun a ha => by simp [MvPolynomial.not_mem_support_iff.mp ha])]
  simp [coeffNorm,ChartSubstitution.weight]

private theorem scaled_norm {k : ℕ} {z : Fin (k+1) → ℂ} (c : NodeChart.Chart z)
    {R ρ : ℝ} (fit : Fits R ρ) (p : Poly (k+1)) :
    coeffNorm (fun _ => 1) (scaledPolynomial c R ρ p) ≤ coeffNorm (fun _ => 1) p := by
  rw [← polynomial_size]
  have hn := chart_size c fit p
  rw [chart_as_polynomial] at hn
  exact (toMixed_norm ..).symm.le.trans hn

/-- Apply the lower-dimensional frame to the actual finite residual. After
decoding, both polynomial families represent the pullback of every original
input on an isotropically smaller chart. All costs/radii precede A. -/
theorem scaled_frame_step (k m b s h : ℕ)
    (ih : ∀ b' s', UniformClaim k m b' s') :
    ∃ L N : ℕ, ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ∃ r : Radius,
      ∀ A : Matrix (Fin b) (Fin s) (Poly (k+1)), (∀ i a, (A i a).totalDegree ≤ m) →
      (A.map (algebraMap _ (FractionRing (Poly (k+1))))).rank + (h+1)=s →
      Nonempty (ScaledFrame A L N C ρ r) := by
  classical
  let j := (k+1)*s^2*m
  let g := (h+1)*j
  let D := (((j+1)^(k+1) : ℕ) : ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨ρ,C,hρ,_,hC,hs⟩ := uniform_residual_descent k b s h m
  obtain ⟨d,N,K,hK,r,lower⟩ := ih (b*(j+m)) (s*j)
  let Bcost := max ((s:ℝ)*D) (max K (C + K*(s*D*C)))
  have b₁ : (s:ℝ)*D ≤ Bcost := le_max_left .. 
  have b₂ : K ≤ Bcost := (le_max_left ..).trans (le_max_right ..)
  have b₃ : C + K*(s*D*C) ≤ Bcost := (le_max_right ..).trans (le_max_right ..)
  refine ⟨j+d,(h+1)+N,Bcost,ρ,hK.trans b₂,hρ,r,?_⟩
  intro A hA hrank
  obtain ⟨β,P,hAP,dP,colP,l,hl,fit,L,hL⟩ := hs A hA hrank
  let z := node (spacing j) β
  let c := NodeChart.chooseChart z
  let R := radius g l
  let φ := scaledPolynomial c R ρ
  let A' := A.map φ
  let P' := P.map φ
  let B := FlattenedSystem.block j m A'
  let v := (liftLinear c fit L).comp (Inputs A).subtype
  let Q := (residualLinear (P.map (chartSymbol c R ρ))).comp v
  let w := (packedLinear j).comp Q
  have split (H : Inputs A) :
      (P.map (chartSymbol c R ρ)).mulVec (MixedSlices.posPart ∘ v H) + Q H =
        toMixed k ∘ pull c fit ∘ H.val := (hL H.val H.property).1
  have vcost (H : Inputs A) : WienerMatrix.vectorSize (v H) ≤ C * vectorSize H.val :=
    (hL H.val H.property).2.1
  have supp (H : Inputs A) : SupportedIn (vectorSlices (Q H)) j := (hL H.val H.property).2.2.1
  have wcost (H : Inputs A) : vectorSize (w H) ≤ s*D*C*vectorSize H.val := by
    obtain ⟨_,_,_,_,_,_,bound,_,_,norm⟩ := hL H.val H.property
    exact norm.le.trans bound
  have bdeg : ∀ i a, (B i a).totalDegree ≤ m := FlattenedSystem.block_degree A'
    (fun i a => (scaled_degree c R ρ _).trans (hA i a))
  have hin (H : Inputs A) : w H ∈ Inputs B := by
    obtain ⟨_,_,_,_,_,_,_,_,hk,_⟩ := hL H.val H.property
    exact hk
  let W := w.codRestrict (Inputs B) hin
  obtain ⟨n,hn,F,hBF,dF,colF,T,hT⟩ := lower B bdeg
  let upper := (onVector (h+1) ((restrictionLinear (k := k+1) r).comp (positive (k := k)))).comp v
  let lowerT := (DecodeTaylor.embedVector k n).comp (T.comp W)
  let G := DecodeFrame.decodeMatrix (j := j) F
  have aP : A'*P'=0 := by
    change A.map φ * P.map φ = _
    rw [← Matrix.map_mul,hAP,Matrix.map_zero _ (map_zero φ)]
  have aG : A'*G=0 := DecodeFrame.decodeMatrix_kernel A'
    (fun i a => (scaled_degree c R ρ _).trans (hA i a)) F hBF
  have hcol (a) : polynomialColumnSize (fun i => P' i a) ≤ Bcost := by
    apply le_trans _ b₁
    calc
      _ ≤ ∑ _i : Fin s, D := Finset.sum_le_sum fun i _ => (scaled_norm c fit (P i a)).trans (colP i a)
      _ = _ := by simp
  refine ⟨⟨z,c,R,(radius_range hl).1.le,fit,h+1+n,Nat.add_le_add_left hn _,FrameJoin.join P' G,
    FrameJoin.join_kernel A' _ _ aP aG,
    FrameJoin.join_degree _ _ (fun i a => (scaled_degree c R ρ _).trans
      ((dP i a).trans (Nat.le_add_right j d))) (DecodeFrame.decodeMatrix_degree F dF),
    FrameJoin.join_columnSize _ _ hcol (fun a =>
      (DecodeFrame.decodeMatrix_columnSize F a).trans ((colF a).trans b₂)),
    FrameJoin.appendLinear upper lowerT,?_,?_⟩⟩
  · intro H
    change vectorSize (Fin.append (upper H) (lowerT H)) ≤ _
    rw [FrameJoin.append_size]
    have vu : vectorSize (upper H) ≤ C*vectorSize H.val := by
      refine (vector_restrict_size r (positive ∘ v H)).trans ((Finset.sum_le_sum ?_).trans (vcost H))
      exact fun i _ => positive_size _
    have vl : vectorSize (lowerT H) ≤ (K*(s*D*C))*vectorSize H.val := by
      change vectorSize (DecodeTaylor.embedVector k n (T (W H))) ≤ _
      rw [DecodeTaylor.size_embedVector,mul_assoc K]
      exact (hT (W H)).1.trans (mul_le_mul_of_nonneg_left (wcost H) hK)
    have hnon : 0 ≤ vectorSize H.val := Finset.sum_nonneg fun i _ => WienerMatrix.size_nonneg _
    exact (add_le_add vu vl).trans (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right b₃ hnon)
  · intro H
    let ψ := (restrictHom (k+1) r).comp (ofPolynomial (Fin (k+1)))
    have hm : (P'.map (ofPolynomial _)).map (toMixed k) = P.map (chartSymbol c R ρ) :=
      Matrix.ext fun i a => (chart_as_polynomial c R ρ _).symm
    have he := positive_split (P'.map (ofPolynomial _)) (v H) (Q H) (pull c fit ∘ H.val)
      (by rw [hm]; exact split H)
    have hh := DecodeTaylor.reconstruct_restricted r F (Q H) (supp H) (positive ∘ Q H)
      (positive_of_supported _ (supp H)) (T (W H)) (hT (W H)).2
    change ((FrameJoin.join P' G).map ψ).mulVec (Fin.append (upper H) (lowerT H)) = _
    rw [FrameJoin.map_join,FrameJoin.join_mulVec]
    funext i
    have hd := congrFun hh i
    change (G.map ψ).mulVec (lowerT H) i = restriction r (positive (Q H i)) at hd
    change (P'.map ψ).mulVec (upper H) i + (G.map ψ).mulVec (lowerT H) i =
      restriction r (pull c fit (H.val i))
    rw [hd]
    have ht := (restrictHom _ r).map_mulVec (P'.map (ofPolynomial _)) (positive ∘ v H) i
    have he' := congrArg (restrictHom _ r) (congrFun he i)
    rw [Pi.add_apply,map_add,ht] at he'
    exact he'

end AD470.TransverseInduction
