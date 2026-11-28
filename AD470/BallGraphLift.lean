import AD470.AffineLift
import AD470.OrdinaryBallFrame
import AD470.FrozenIsometry

/-! A bounded first lift on arbitrary Euclidean balls for polynomial image
sections, with the returned polynomial columns measured at the actual center. -/

noncomputable section
open scoped BigOperators Matrix
open Metric
namespace AD470.BallGraphLift
open BallFrame BallInput OrdinaryBallFrame AffineLift LocalKernel
open JetTransport (translate jetNorm)

abbrev E (k : ℕ) := EuclideanSpace ℂ (Fin k)

variable {k m s : ℕ}

def half (ρ : Radius) : Radius :=
  ⟨ρ.val/2,half_pos ρ.property.1,(half_le_self ρ.property.1.le).trans ρ.property.2⟩

def fromUnit (a : E k) (τ : Radius) (x : E k) := a + (τ.val : ℂ) • x
def toUnit (a : E k) (τ : Radius) (z : E k) := ((τ.val : ℂ)⁻¹) • (z-a)

private theorem from_diff (a : E k) (τ : Radius) : Differentiable ℂ (fromUnit a τ) :=
  (differentiable_const _).add (differentiable_id.const_smul _)

private theorem to_diff (a : E k) (τ : Radius) : Differentiable ℂ (toUnit a τ) :=
  (differentiable_id.sub (differentiable_const _)).const_smul _

private theorem from_to (a : E k) (τ : Radius) (z : E k) : fromUnit a τ (toUnit a τ z) = z := by
  simp [fromUnit,toUnit,smul_smul,show (τ.val : ℂ) ≠ 0 by exact_mod_cast τ.property.1.ne']

private theorem from_dist (a : E k) (τ : Radius) (x : E k) :
    dist (fromUnit a τ x) a = τ.val * ‖x‖ := by
  simp [fromUnit,dist_eq_norm,norm_smul,Complex.norm_real,Real.norm_of_nonneg τ.property.1.le]

private theorem from_half (a : E k) (ρ : Radius) {x : E k} (hx : x ∈ ball 0 1) :
    fromUnit a (half ρ) x ∈ closedBall a (ρ.val/2) := by
  rw [mem_closedBall,from_dist]
  exact mul_le_of_le_one_right (half_pos ρ.property.1).le (mem_ball_zero_iff.mp hx).le

private theorem to_mem (a : E k) (τ r : Radius) {z : E k} (hz : z ∈ ball a (τ.val*r.val)) :
    toUnit a τ z ∈ ball 0 r.val := by
  rw [mem_ball_zero_iff,toUnit,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg τ.property.1.le,
    ← div_eq_inv_mul]
  exact (div_lt_iff₀ τ.property.1).mpr (by simpa only [dist_eq_norm,mul_comm] using hz)

private theorem eval_pull (a : E k) (τ : Radius) (x : E k) (p : LocalKernel.Poly k) :
    MvPolynomial.eval (fun i => x i) (pull (fun i => a i) τ p) =
      MvPolynomial.eval (fun i => fromUnit a τ x i) p := by
  rw [pull,RingHom.comp_apply,scale_eval]
  exact JetTransport.eval_translate _ _ _

private theorem eval_undo (a : E k) (τ : Radius) (z : E k) (p : LocalKernel.Poly k) :
    MvPolynomial.eval (fun i => z i) (undo (fun i => a i) τ p) =
      MvPolynomial.eval (fun i => toUnit a τ z i) p := by
  change MvPolynomial.eval _ (translate _ (scalePoly _ _ p)) = _
  rw [JetTransport.eval_translate,scale_eval]
  congr 2
  funext i
  change (τ.val : ℂ)⁻¹ * (-a i+z i) = (τ.val : ℂ)⁻¹*(z i-a i)
  ring

/-- Restrict an initially unbounded holomorphic preimage to a relatively
compact half-ball before normalization. -/
private def halfHol (a : E k) (ρ : Radius) (f : E k → ℂ) (hf : DifferentiableOn ℂ f (ball a ρ.val)) :
    Hol k := by
  have hinc := closedBall_subset_ball (x := a) (half_lt_self ρ.property.1)
  refine ⟨f ∘ fromUnit a (half ρ),
    hf.comp (from_diff a _).differentiableOn (fun _ hx => hinc (from_half a ρ hx)),?_⟩
  obtain ⟨M,hM⟩ := (isCompact_closedBall a (ρ.val/2)).bddAbove_image (hf.continuousOn.mono hinc).norm
  exact ⟨M,fun x hx => hM ⟨_,from_half a ρ hx,rfl⟩⟩

private def graphSection (A : Fin s → LocalKernel.Poly k) (t : ℂ) (ht : t ≠ 0)
    (F : Hol k) (f : Fin s → Hol k)
    (h : ∀ x ∈ ball 0 1, ∑ i, MvPolynomial.eval (fun j => x j) (A i)*(f i).val x = F.val x) :
    Sections (GraphDivision.graph A t) := by
  let H := Fin.cons (α := fun _ : Fin (s+1) => Hol k) F (fun i => t • f i)
  refine ⟨H,?_⟩
  intro x hx
  funext i
  change (∑ j, MvPolynomial.eval (fun a => x a) (GraphDivision.graph A t i j)*(H j).val x) = 0
  rw [Fin.sum_univ_succ]
  simp only [H,GraphDivision.graph,Fin.cons_zero,Fin.cons_succ,map_one,one_mul,map_neg,map_mul,
    MvPolynomial.eval_C, neg_mul,Finset.sum_neg_distrib,← sub_eq_add_neg,sub_eq_zero]
  rw [← h x hx]
  apply Finset.sum_congr rfl
  intro j _
  change _ = (_*t⁻¹)*(t*(f j).val x)
  field_simp
  ring

private theorem top_jet {n : ℕ} (P : Matrix (Fin (s+1)) (Fin n) (LocalKernel.Poly k)) (j : Fin n) :
    jetNorm (P 0 j) ≤ columnFactorial (fun i => P i j) := by
  have he (p : LocalKernel.Poly k) : factorialSq p = fockSq p := by
    simp [factorialSq,fockSq,factorialWeight,Complex.normSq_eq_norm_sq]
  unfold jetNorm columnFactorial
  simp_rw [he]
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum (fun i _ => fockSq_nonneg (P i j)) (Finset.mem_univ 0)

/-- At the first differential the abstract frozen norm is exactly the
Gaussian polynomial norm of the translated scalar polynomial. -/
theorem first_frozen (I : Ideal (LocalKernel.Poly k)) (L : ℕ) (a : E k)
    (u : Fin (FixedComplex.first I L).source → ℂ) :
    Real.sqrt (FrozenTransport.movingSq I L (fun i => a i) 0 u) =
      jetNorm (translate (fun i => a i) (FixedComplex.combination (FixedComplex.first I L) u 0)) := by
  let p := FixedComplex.combination (FixedComplex.first I L) u
  let a' := fun i => a i
  have he : JetEmbedding.adjoin JetEmbedding.scalar.T a' p = translate a' (p 0) := by
    apply MvPolynomial.ext
    intro α
    rw [JetEmbedding.adjoin_coeff]
    rfl
  change Real.sqrt (JetTransport.slotSq Complex.normSq (JetEmbedding.adjoin JetEmbedding.scalar.T a' p)) = _
  rw [he]
  rfl

/-- Assemble the finite polynomial graph columns into a holomorphic section
in the actual first fixed coefficient space, with its center-frozen norm. -/
theorem assemble {n L : ℕ} (I : Ideal (LocalKernel.Poly k)) (a : E k) (D : Set (E k))
    (e : Fin n → LocalKernel.Poly k) (g : Fin n → E k → ℂ) (B : Fin n → ℝ) (W : ℝ)
    (he : ∀ j, e j ∈ I ∧ (e j).totalDegree ≤ L ∧ jetNorm (translate (fun i => a i) (e j)) ≤ W)
    (hg : ∀ j, DifferentiableOn ℂ (g j) D ∧ ∀ z ∈ D, ‖g j z‖ ≤ B j) :
    ∃ v : E k → (Fin (FixedComplex.first I L).source → ℂ), DifferentiableOn ℂ v D ∧
      (∀ z ∈ D, Real.sqrt (FrozenTransport.movingSq I L (fun i => a i) 0 (v z)) ≤ (∑ j, B j)*W) ∧
      ∀ z, (((FixedComplex.first I L).matrix.map (MvPolynomial.eval (fun i => z i))).mulVec (v z)) 0 =
        ∑ j, MvPolynomial.eval (fun i => z i) (e j)*g j z := by
  let P := FixedComplex.first I L
  choose u hu using fun j => FixedComplex.first_represents I L (e j) (he j).1 (he j).2.1
  let v (z : E k) := ∑ j, g j z • u j
  refine ⟨v,DifferentiableOn.sum (fun j _ => (hg j).1.smul_const (u j)),?_,?_⟩
  · intro z hz
    let V := FrozenIsometry.change I L (fun i => a i) 0
    have hV j : ‖V (u j)‖ ≤ W := by
      rw [FrozenIsometry.change_norm,first_frozen]
      change jetNorm (translate _ (∑ i, u j i • P.matrix 0 i)) ≤ _
      rw [show (∑ i, u j i • P.matrix 0 i) = e j from hu j]
      exact (he j).2.2
    rw [← FrozenIsometry.change_norm]
    change ‖V (∑ j, g j z • u j)‖ ≤ _
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [map_smul,norm_smul]
    exact mul_le_mul ((hg j).2 _ hz) (hV j) (norm_nonneg _) ((norm_nonneg _).trans ((hg j).2 _ hz))
  · intro z
    let ev := MvPolynomial.eval (fun i => z i)
    let M := P.matrix.map ev
    change M.mulVec (∑ j, g j z • u j) 0 = _
    change M.mulVecLin (∑ j, g j z • u j) 0 = _
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    have h := congrArg ev (hu j)
    simp only [ev,map_sum,MvPolynomial.smul_eq_C_mul,map_mul,MvPolynomial.eval_C] at h
    change g j z * (∑ i, ev (P.matrix 0 i)*u j i) = ev (e j) * g j z
    rw [← h]
    simp only [mul_comm]
    rfl

/-- Uniform shifted-ball image lift. The preimage is only required to be
holomorphic. The output functions are defined on the ambient space and are
holomorphic and bounded on the explicitly stated smaller original ball. -/
theorem uniform (k m s : ℕ) :
    ∃ L N : ℕ, m ≤ L ∧ ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ ∃ r : Radius,
    ∀ (A : Fin s → LocalKernel.Poly k), (∀ i, (A i).totalDegree ≤ m) →
    ∀ (a : E k) (ρ : Radius) (F : E k → ℂ) (M : ℝ), 0 ≤ M →
      DifferentiableOn ℂ F (ball a ρ.val) → (∀ z ∈ ball a ρ.val, ‖F z‖ ≤ M) →
      (∃ f : Fin s → E k → ℂ, (∀ i, DifferentiableOn ℂ (f i) (ball a ρ.val)) ∧
        ∀ z ∈ ball a ρ.val, ∑ i, MvPolynomial.eval (fun l => z l) (A i)*f i z = F z) →
      ∃ n ≤ N, ∃ e : Fin n → LocalKernel.Poly k,
        (∀ j, e j ∈ Ideal.span (Set.range A) ∧ (e j).totalDegree ≤ L ∧
          jetNorm (translate (fun i => a i) (e j)) ≤ (ρ.val/2)⁻¹^L*K) ∧
        ∃ (g : Fin n → E k → ℂ) (B : Fin n → ℝ), (∑ j, B j) ≤ C*M ∧
          (∀ j, DifferentiableOn ℂ (g j) (ball a ((ρ.val/2)*r.val)) ∧
            ∀ z ∈ ball a ((ρ.val/2)*r.val), ‖g j z‖ ≤ B j) ∧
          ∀ z ∈ ball a ((ρ.val/2)*r.val), ∑ j, MvPolynomial.eval (fun i => z i) (e j)*g j z = F z := by
  obtain ⟨l,N,K,C,hK,hC,r,hframe⟩ := OrdinaryBallFrame.uniform k m 1 (s+1)
  let L := max m l
  let D := (((L+1)^k : ℕ) : ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let W := Real.sqrt (L.factorial : ℝ) * (D*K)
  have hW : 0 ≤ W := by dsimp [W,D]; positivity
  refine ⟨L,N,le_max_left ..,W,C,hW,hC,r,?_⟩
  intro A hA a ρ F M hM hF hsize hf
  let τ := half ρ
  have hinc : ball a (τ.val*r.val) ⊆ ball a ρ.val := ball_subset_ball
    ((mul_le_of_le_one_right τ.property.1.le r.property.2).trans (half_le_self ρ.property.1.le))
  by_cases hz : M = 0
  · subst M
    refine ⟨0,Nat.zero_le _,Fin.elim0,fun i => i.elim0,Fin.elim0,Fin.elim0,by simp,
      fun i => i.elim0,?_⟩
    intro z h
    simpa using (norm_le_zero_iff.mp (hsize z (hinc h))).symm
  obtain ⟨f,hd,he⟩ := hf
  let G := halfHol a ρ F hF
  let u (i) := halfHol a ρ (f i) (hd i)
  let A' i := pull (fun i => a i) τ (A i)
  choose b hb using fun i => (u i).property.2
  let B := ∑ i, max 0 (b i)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => le_max_left ..)
  have hbi i : b i ≤ B := (le_max_right ..).trans
    (Finset.single_le_sum (fun j _ => le_max_left 0 (b j)) (Finset.mem_univ i))
  let t := M / (1+B)
  have ht : 0 < t := div_pos (lt_of_le_of_ne hM (Ne.symm hz)) (by linarith)
  have htB : t*B ≤ M := (mul_le_mul_of_nonneg_left (show B ≤ 1+B by linarith) ht.le).trans_eq
    (div_mul_cancel₀ _ (by linarith))
  have hunit (x) (hx : x ∈ ball 0 1) : fromUnit a τ x ∈ ball a ρ.val :=
    closedBall_subset_ball (half_lt_self ρ.property.1) (from_half a ρ hx)
  have graphEq (x) (hx : x ∈ ball 0 1) :
      (∑ i, MvPolynomial.eval (fun j => x j) (A' i)*(u i).val x) = G.val x := by
    change (∑ i, MvPolynomial.eval _ (pull _ τ (A i))*f i (fromUnit a τ x)) = F (fromUnit a τ x)
    simpa only [eval_pull] using he (fromUnit a τ x) (hunit x hx)
  let H := graphSection A' (t:ℂ) (by exact_mod_cast ht.ne') G u graphEq
  obtain ⟨S⟩ := hframe (GraphDivision.graph A' t)
    (GraphDivision.graph_degree A' (fun i => (pull_degree ..).trans (hA i)) _)
  obtain ⟨b',hb',hsum⟩ := S.bound H M (by
    refine Fin.cases ?_ (fun i => ?_)
    · intro x hx
      change ‖F (fromUnit a τ x)‖ ≤ M
      exact hsize _ (hunit x hx)
    · intro x hx
      change ‖(t:ℂ)*(u i).val x‖ ≤ M
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le]
      exact (mul_le_mul_of_nonneg_left ((hb i x hx).trans (hbi i)) ht.le).trans htB)
  choose g hg hgrep using S.holomorphic H
  let e j := undo (fun i => a i) τ (S.P 0 j)
  refine ⟨S.n,S.count,e,?_,fun j => g j ∘ toUnit a τ,b',hsum,?_,?_⟩
  · intro j
    have hdeg : (S.P 0 j).totalDegree ≤ L := (S.degree 0 j).trans (le_max_right ..)
    have hsize' : ChartSubstitution.coeffNorm (fun _ => 1) (S.P 0 j) ≤ D*K :=
      (JetTransport.coeffNorm_le_jetNorm _ hdeg).trans (mul_le_mul_of_nonneg_left
        ((top_jet _ j).trans (S.factorial j)) hD)
    refine ⟨undo_mem _ _ _ _ (GraphDivision.top_in_ideal A' _ _ S.kernel j),
      (undo_degree ..).trans hdeg,(frozen_cost _ _ _ hdeg).trans ?_⟩
    calc
      _ ≤ Real.sqrt (L.factorial : ℝ) * (τ.val⁻¹^L*(D*K)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsize'
          (pow_nonneg (inv_nonneg.mpr τ.property.1.le) _)) (Real.sqrt_nonneg _)
      _ = _ := by change _ = τ.val⁻¹^L*(Real.sqrt _*(D*K)); ring
  · intro j
    refine ⟨(hg j).comp (to_diff a _).differentiableOn (fun _ hz => to_mem a τ r hz),?_⟩
    intro z hz'
    exact (congrArg norm (hgrep j ⟨_,to_mem a τ r hz'⟩)).le.trans (hb' j _)
  · intro z hz'
    let x : Ball k r.val := ⟨toUnit a τ z,to_mem a τ r hz'⟩
    have h := S.represents H x 0
    change (∑ j, _ * _) = G.val x.val at h
    change (∑ j, MvPolynomial.eval _ (undo _ _ _) * g j x.val) = _
    simp_rw [eval_undo]
    simp_rw [hgrep]
    refine h.trans ?_
    change F (fromUnit a τ (toUnit a τ z)) = F z
    rw [from_to]

/-- The initial complex differential admits an actual holomorphic lift into
its single fixed ideal space. Its frozen norm costs a uniform constant
times (2/ρ)^L times the supremum bound on F. -/
theorem fixed_lift (k m s : ℕ) :
    ∃ L : ℕ, m ≤ L ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ r : Radius,
      ∀ (A : Fin s → LocalKernel.Poly k), (∀ i, (A i).totalDegree ≤ m) →
      let I := Ideal.span (Set.range A)
      let P := FixedComplex.first I L
      ∀ (a : E k) (ρ : Radius) (F : E k → ℂ) (M : ℝ), 0 ≤ M →
        DifferentiableOn ℂ F (ball a ρ.val) → (∀ z ∈ ball a ρ.val, ‖F z‖ ≤ M) →
        (∃ f : Fin s → E k → ℂ, (∀ i, DifferentiableOn ℂ (f i) (ball a ρ.val)) ∧
          ∀ z ∈ ball a ρ.val, ∑ i, MvPolynomial.eval (fun l => z l) (A i)*f i z = F z) →
        ∃ v : E k → (Fin P.source → ℂ), DifferentiableOn ℂ v (ball a ((ρ.val/2)*r.val)) ∧
          ∀ z ∈ ball a ((ρ.val/2)*r.val),
            ((P.matrix.map (MvPolynomial.eval (fun i => z i))).mulVec (v z)) 0 = F z ∧
            Real.sqrt (FrozenTransport.movingSq I L (fun i => a i) 0 (v z)) ≤ ((ρ.val/2)⁻¹^L*C)*M := by
  obtain ⟨L,N,hL,K,C,hK,hC,r,h⟩ := uniform k m s
  refine ⟨L,hL,K*C,mul_nonneg hK hC,r,?_⟩
  intro A hA
  dsimp only
  intro a ρ F M hM hF hsize hf
  obtain ⟨n,_,e,he,g,B,hB,hg,hrep⟩ := h A hA a ρ F M hM hF hsize hf
  have hw : 0 ≤ (ρ.val/2)⁻¹^L*K :=
    mul_nonneg (pow_nonneg (inv_nonneg.mpr (half_pos ρ.property.1).le) _) hK
  obtain ⟨v,hv,hs,heval⟩ := assemble _ a _ e g B _ he hg
  refine ⟨v,hv,?_⟩
  intro z hz
  refine ⟨(heval z).trans (hrep z hz),(hs z hz).trans ?_⟩
  exact (mul_le_mul_of_nonneg_right hB hw).trans_eq (by ring)

end AD470.BallGraphLift
