import AD470.FixedBallCutoff
import AD470.HigherColumnCost
import AD470.BallGraphLift

/-! Ordinary-ball lifting into the actual next finite coefficient space. -/
noncomputable section
open scoped BigOperators Matrix
open Metric
namespace AD470.HigherBallLift

open FixedComplex FrozenTransport FrozenIsometry HigherColumnCost AffineKernelColumn
open LocalKernel (Radius)
open BallGraphLift (E fromUnit toUnit)
variable {k : ℕ}

private theorem eval_combo (P : Differential k) (v : Fin P.source → ℂ) (y : Fin k → ℂ) :
    MvPolynomial.eval y ∘ combination P v = (P.matrix.map (MvPolynomial.eval y)).mulVec v := by
  funext i
  simp [combination,Matrix.mulVec,dotProduct,MvPolynomial.smul_eq_C_mul,mul_comm]

private theorem eval_pull (a : E k) (σ : Radius) (x : E k) (p : Poly k) :
    MvPolynomial.eval (fun i => x i) (AffineLift.pull (fun i => a i) σ p) =
      MvPolynomial.eval (fun i => fromUnit a σ x i) p := by
  rw [AffineLift.pull,RingHom.comp_apply,BallFrame.scale_eval]
  exact JetTransport.eval_translate _ _ _

private theorem eval_column (a : E k) (σ : Radius) {s t : ℕ}
    (B : Matrix (Fin s) (Fin t) ℂ) (q : Fin t → Poly k) (x : E k) :
    MvPolynomial.eval (fun i => fromUnit a σ x i) ∘ column (fun i => a i) σ B q =
      B.mulVec (MvPolynomial.eval (fun i => x i) ∘ q) := by
  funext i
  change MvPolynomial.eval _ (column _ _ _ _ i) = _
  rw [← eval_pull, column_pull]
  rw [(MvPolynomial.eval (fun i => x i)).map_mulVec]
  simp [Matrix.mulVec,dotProduct]

private theorem norm_sum {d : ℕ} (I : Ideal (Poly k)) (L n : ℕ) (a : Fin k → ℂ)
    (u : Fin d → (Fin (sequence I L n).source → ℂ)) (g : Fin d → ℂ) (B : Fin d → ℝ)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ j, Real.sqrt (movingSq I L a n (u j)) ≤ W)
    (hb : ∀ j, ‖g j‖ ≤ B j) :
    Real.sqrt (movingSq I L a n (∑ j, g j • u j)) ≤ W * ∑ j, B j := by
  rw [← change_norm,map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [map_smul,norm_smul,change_norm,mul_comm]
  exact mul_le_mul (hw j) (hb j) (norm_nonneg _) hW

/-- Lift the unit-ball section in the normalized row and return its original
fiber coordinates at corresponding physical points. The output section here
is parametrized holomorphically by x with z=a+ρx. -/
theorem normalized (I : Ideal (Poly k)) (L n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : Radius,
    ∀ (a : E k) (ρ : Radius),
      let P := sequence I L n
      let P' := sequence I L (n+1)
      let B := inverseMatrix I L (fun i => a i) n
      ∀ (H : BallInput.Sections (rowInChart (fun i => a i) ρ P B)) (M : ℝ),
        (∀ i x, x ∈ ball 0 1 → ‖(H.val i).val x‖ ≤ M) →
        ∃ v : E k → (Fin P'.source → ℂ), DifferentiableOn ℂ v (ball 0 δ.val) ∧
          ∀ x ∈ ball 0 δ.val,
            (P'.matrix.map (MvPolynomial.eval (fun i => fromUnit a ρ x i))).mulVec (v x) =
              B.mulVec (fun i => (H.val i).val x) ∧
            Real.sqrt (movingSq I L (fun i => a i) (n+1) (v x)) ≤ (ρ.val⁻¹^P'.degree*C)*M := by
  let P := sequence I L n
  let P' := sequence I L (n+1)
  obtain ⟨N,K,C,hK,hC,δ,hs⟩ := FixedBallCutoff.uniform P
  refine ⟨K*C,mul_nonneg hK hC,δ,?_⟩
  intro a ρ
  dsimp only
  intro H M hM
  let A := fun i => a i
  let B := inverseMatrix I L A n
  let R := rowInChart A ρ P B
  obtain ⟨F⟩ := hs R (chart_degree A ρ P B)
  let q (j : Fin F.n) (i : Fin P.source) := F.P i j
  have hk (j : Fin F.n) : R.mulVec (q j) = 0 := funext fun i => congrFun (congrFun F.kernel i) j
  choose u hu _hExact hcost using fun j => fixed_column I L n A ρ (q j) (hk j) (fun i => F.degree i j)
  obtain ⟨D,hD,hbound⟩ := F.bound H M hM
  choose g hg hfunc using F.holomorphic H
  let v (x : E k) := ∑ j, g j x • u j
  refine ⟨v,DifferentiableOn.sum (fun j _ => (hg j).smul_const (u j)),?_⟩
  intro x hx
  let y : Fin k → ℂ := fun i => fromUnit a ρ x i
  let S := P'.matrix.map (MvPolynomial.eval y)
  let ev := MvPolynomial.eval (fun i => x i)
  have hcol j : S.mulVec (u j) = B.mulVec (ev ∘ q j) :=
    (eval_combo P' (u j) y).symm.trans ((congrArg (fun f => MvPolynomial.eval y ∘ f) (hu j)).trans
      (eval_column a ρ B (q j) x))
  have hinput : ∑ j, g j x • (ev ∘ q j) = fun i => (H.val i).val x := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply]
    calc
      _ = ∑ j, ev (F.P i j)*F.functions H j ⟨x,hx⟩ := Finset.sum_congr rfl (fun j _ => by
        rw [← hfunc j ⟨x,hx⟩]; exact mul_comm ..)
      _ = _ := F.represents H ⟨x,hx⟩ i
  constructor
  · change S.mulVecLin (∑ j, g j x • u j) = B.mulVecLin _
    rw [← hinput,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,map_smul]
    exact congrArg (g j x • ·) (hcol j)
  · let W := ρ.val⁻¹^P'.degree*K
    have hpow : 0 ≤ ρ.val⁻¹^P'.degree := pow_nonneg (inv_nonneg.mpr ρ.property.1.le) _
    have hW : 0 ≤ W := mul_nonneg hpow hK
    have hw (j : Fin F.n) : Real.sqrt (movingSq I L A (n+1) (u j)) ≤ W := by
      refine (Real.sqrt_le_sqrt (hcost j)).trans ?_
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpow,Real.sqrt_sq (show 0 ≤ BallFrame.columnFactorial (q j) from Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (F.factorial j) hpow
    refine (norm_sum I L (n+1) A u (fun j => g j x) D hW hw (fun j => ?_)).trans ?_
    · exact (congrArg norm (hfunc j ⟨x,hx⟩)).le.trans (hD j ⟨x,hx⟩)
    · exact (mul_le_mul_of_nonneg_left hbound hW).trans_eq (by unfold W; ring)

private theorem from_mem (a : E k) (ρ : Radius) {x : E k} (hx : x ∈ ball 0 1) :
    fromUnit a ρ x ∈ ball a ρ.val := by
  rw [mem_ball,dist_eq_norm,fromUnit,add_sub_cancel_left,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg ρ.property.1.le]
  simpa only [mul_one] using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx) ρ.property.1

private theorem to_mem (a : E k) (ρ δ : Radius) {z : E k} (hz : z ∈ ball a (ρ.val*δ.val)) :
    toUnit a ρ z ∈ ball 0 δ.val := by
  rw [mem_ball_zero_iff,toUnit,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg ρ.property.1.le,
    ← div_eq_inv_mul]
  exact (div_lt_iff₀ ρ.property.1).mpr (by simpa only [dist_eq_norm,mul_comm] using hz)

private theorem from_to (a : E k) (ρ : Radius) (z : E k) : fromUnit a ρ (toUnit a ρ z) = z := by
  simp [fromUnit,toUnit,smul_smul,show (ρ.val : ℂ) ≠ 0 by exact_mod_cast ρ.property.1.ne']

/-- The higher lift on the physical ball B(a,ρ). Both the hypothesis and the
output are measured in the actual coefficient-space norms frozen at a. -/
theorem physical (I : Ideal (Poly k)) (L n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : Radius,
    ∀ (a : E k) (ρ : Radius),
      let P := sequence I L n
      let P' := sequence I L (n+1)
      ∀ (F : E k → (Fin P.source → ℂ)) (M : ℝ), DifferentiableOn ℂ F (ball a ρ.val) →
        (∀ z ∈ ball a ρ.val, (P.matrix.map (MvPolynomial.eval (fun i => z i))).mulVec (F z) = 0) →
        (∀ z ∈ ball a ρ.val, Real.sqrt (movingSq I L (fun i => a i) n (F z)) ≤ M) →
        ∃ v : E k → (Fin P'.source → ℂ), DifferentiableOn ℂ v (ball a (ρ.val*δ.val)) ∧
          ∀ z ∈ ball a (ρ.val*δ.val),
            (P'.matrix.map (MvPolynomial.eval (fun i => z i))).mulVec (v z) = F z ∧
            Real.sqrt (movingSq I L (fun i => a i) (n+1) (v z)) ≤ (ρ.val⁻¹^P'.degree*C)*M := by
  obtain ⟨C,hC,δ,hs⟩ := normalized I L n
  refine ⟨C,hC,δ,?_⟩
  intro a ρ
  dsimp only
  intro F M hF hker hnorm
  let A := fun i => a i
  let P := sequence I L n
  let V := tupleChange I L A n
  let B := inverseMatrix I L A n
  let G (x : E k) := V (F (fromUnit a ρ x))
  have hfrom : Differentiable ℂ (fromUnit a ρ) :=
    (differentiable_const _).add (differentiable_id.const_smul _)
  have hto : Differentiable ℂ (toUnit a ρ) :=
    (differentiable_id.sub (differentiable_const _)).const_smul _
  have hG : DifferentiableOn ℂ G (ball 0 1) := by
    apply (V.toLinearMap.toContinuousLinearMap.differentiable.comp_differentiableOn _)
    exact hF.comp hfrom.differentiableOn (fun _ hx => from_mem a ρ hx)
  have hsup (i) (x : E k) (hx : x ∈ ball 0 1) : ‖G x i‖ ≤ M := by
    have h := PiLp.norm_apply_le (change I L A n (F (fromUnit a ρ x))) i
    exact h.trans ((change_norm ..).le.trans (hnorm _ (from_mem a ρ hx)))
  have hBG (x : E k) : B.mulVec (G x) = F (fromUnit a ρ x) := by
    rw [inverseMatrix_apply]
    exact V.symm_apply_apply _
  let R := rowInChart A ρ P B
  let H : BallInput.Sections R := by
    refine ⟨fun i => ⟨fun x => G x i,(differentiableOn_pi.mp hG) i,M,hsup i⟩,?_⟩
    intro x hx
    let e := MvPolynomial.eval (fun i => x i)
    have hmat : R.map e = P.matrix.map (MvPolynomial.eval (fun i => fromUnit a ρ x i)) * B := by
      change ((P.matrix.map (AffineLift.pull A ρ))*(B.map (MvPolynomial.C : ℂ →+* Poly k))).map e = _
      rw [Matrix.map_mul]
      have h₁ : (P.matrix.map (AffineLift.pull A ρ)).map e =
        P.matrix.map (MvPolynomial.eval (fun i => fromUnit a ρ x i)) := Matrix.ext fun i j => eval_pull a ρ x _
      have h₂ : (B.map (MvPolynomial.C : ℂ →+* Poly k)).map e = B := by
        ext i j
        simp [e]
      rw [h₁,h₂]
    change (R.map e).mulVec (G x) = 0
    rw [hmat,← Matrix.mulVec_mulVec,hBG]
    exact hker _ (from_mem a ρ hx)
  obtain ⟨w,hw,he⟩ := hs a ρ H M hsup
  refine ⟨w ∘ toUnit a ρ,hw.comp hto.differentiableOn (fun _ hz => to_mem a ρ δ hz),?_⟩
  intro z hz
  obtain ⟨hrep,hbound⟩ := he _ (to_mem a ρ δ hz)
  refine ⟨?_,hbound⟩
  change ((sequence I L (n+1)).matrix.map (MvPolynomial.eval (fun i => fromUnit a ρ (toUnit a ρ z) i))).mulVec
    (w (toUnit a ρ z)) = B.mulVec (G (toUnit a ρ z)) at hrep
  rwa [hBG,from_to] at hrep

end AD470.HigherBallLift
