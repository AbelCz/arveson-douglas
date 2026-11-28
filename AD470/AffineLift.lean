import AD470.FixedComplex
import AD470.BallFrame
import AD470.JetTransport

/-! Affine pullback of the first graph lift, measured at its actual center. -/
noncomputable section
open scoped BigOperators
namespace AD470.AffineLift
open LocalKernel PowerSeriesWiener
open JetTransport (translate jetNorm)
open BallFrame (scalePoly)
open ChartSubstitution (coeffNorm)
open WienerMatrix (size)

variable {k : ℕ}

def pull (a : Fin k → ℂ) (σ : Radius) : AD470.Poly k →+* AD470.Poly k :=
  (scalePoly k (σ.val : ℂ)).comp (translate a).toRingHom

def undo (a : Fin k → ℂ) (σ : Radius) : AD470.Poly k →+* AD470.Poly k :=
  (translate (-a)).toRingHom.comp (scalePoly k (σ.val : ℂ)⁻¹)

private theorem translate_zero (p : AD470.Poly k) : translate 0 p = p := by
  apply MvPolynomial.funext
  simp [JetTransport.eval_translate]

theorem frozen_undo (a : Fin k → ℂ) (σ : Radius) (p : AD470.Poly k) :
    translate a (undo a σ p) = scalePoly k (σ.val : ℂ)⁻¹ p := by
  change translate a (translate (-a) _) = _
  rw [JetTransport.translate_translate, neg_add_cancel, translate_zero]

theorem pull_undo (a : Fin k → ℂ) (σ : Radius) (p : AD470.Poly k) : pull a σ (undo a σ p) = p := by
  change scalePoly k (σ.val : ℂ) (translate a (undo a σ p)) = p
  rw [frozen_undo]
  have ht : (σ.val : ℂ) ≠ 0 := by exact_mod_cast σ.property.1.ne'
  simpa only [inv_inv] using BallFrame.scale_cancel (inv_ne_zero ht) p

theorem undo_pull (a : Fin k → ℂ) (σ : Radius) (p : AD470.Poly k) : undo a σ (pull a σ p) = p := by
  have ht : (σ.val : ℂ) ≠ 0 := by exact_mod_cast σ.property.1.ne'
  change translate (-a) (scalePoly k (σ.val : ℂ)⁻¹ (scalePoly k (σ.val : ℂ) (translate a p))) = p
  rw [BallFrame.scale_cancel ht,JetTransport.translate_translate,add_neg_cancel,translate_zero]

theorem pull_degree (a : Fin k → ℂ) (σ : Radius) (p : AD470.Poly k) :
    (pull a σ p).totalDegree ≤ p.totalDegree :=
  (BallFrame.scale_degree _ _).trans (JetTransport.translate_degree _ _)

theorem undo_degree (a : Fin k → ℂ) (σ : Radius) (p : AD470.Poly k) :
    (undo a σ p).totalDegree ≤ p.totalDegree :=
  (JetTransport.translate_degree _ _).trans (BallFrame.scale_degree _ _)

private theorem mem_after_inverse {k s : ℕ} (f g : AD470.Poly k →+* AD470.Poly k) (hgf : ∀ p, g (f p) = p)
    (A : Fin s → AD470.Poly k) (p : AD470.Poly k) (h : p ∈ Ideal.span (Set.range (fun i => f (A i)))) :
    g p ∈ Ideal.span (Set.range A) := by
  let I := Ideal.span (Set.range A)
  have hin : Ideal.span (Set.range (fun i => f (A i))) ≤ I.comap g := by
    apply Ideal.span_le.mpr
    rintro x ⟨i,rfl⟩
    apply Ideal.mem_comap.mpr
    rw [hgf]
    exact Ideal.subset_span (Set.mem_range_self i)
  exact Ideal.mem_comap.mp (hin h)

theorem undo_mem {s : ℕ} (a : Fin k → ℂ) (σ : Radius) (A : Fin s → AD470.Poly k)
    (p : AD470.Poly k) (h : p ∈ Ideal.span (Set.range (fun i => pull a σ (A i)))) :
    undo a σ p ∈ Ideal.span (Set.range A) :=
  mem_after_inverse (pull a σ) (undo a σ) (undo_pull a σ) A p h

theorem frozen_cost (a : Fin k → ℂ) (σ : Radius) {L : ℕ} (p : AD470.Poly k)
    (hd : p.totalDegree ≤ L) :
    jetNorm (translate a (undo a σ p)) ≤
      Real.sqrt (L.factorial : ℝ) * (σ.val⁻¹^L * coeffNorm (fun _ => 1) p) := by
  rw [frozen_undo]
  exact (JetTransport.jetNorm_le_coeffNorm _ ((BallFrame.scale_degree _ _).trans hd)).trans
    (mul_le_mul_of_nonneg_left (BallFrame.inverse_size σ p hd) (Real.sqrt_nonneg _))

/-- Shifted generator rows with arbitrary coefficients, preimages and centers. The
polynomial columns returned are in the original fixed ideal cutoff. Their Gaussian
jet norms at the center only pay for the radius, independent of the center. -/
theorem first_local_columns (k m s : ℕ) :
    ∃ L N : ℕ, m ≤ L ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ r : Radius,
    ∀ (A : Fin s → AD470.Poly k), (∀ i, (A i).totalDegree ≤ m) →
    ∀ (a : Fin k → ℂ) (σ : Radius) (F : Taylor k),
      (∃ f : Fin s → Taylor k, ∑ i, ofPolynomial _ (pull a σ (A i)) * f i = F) →
      ∃ n ≤ N, ∃ e : Fin n → AD470.Poly k,
        (∀ j, e j ∈ Ideal.span (Set.range A) ∧ (e j).totalDegree ≤ L ∧
          jetNorm (translate a (e j)) ≤ Real.sqrt (L.factorial : ℝ) * (σ.val⁻¹^L * C)) ∧
        ∃ g : Fin n → Taylor k, vectorSize g ≤ C * size F ∧
          ∑ j, restrictHom k r (ofPolynomial _ (pull a σ (e j))) * g j = restriction r F := by
  obtain ⟨l,N,C,hC,r,h⟩ := GraphDivision.uniform_image_lift k m s
  let L := max m l
  refine ⟨L,N,le_max_left ..,C,hC,r,?_⟩
  intro A hd a σ F hF
  obtain ⟨n,hn,p,hp,g,hg,hs⟩ := h (fun i => pull a σ (A i))
    (fun i => (pull_degree _ _ _).trans (hd i)) F hF
  refine ⟨n,hn,fun j => undo a σ (p j),?_,g,hg,?_⟩
  · intro j
    obtain ⟨hm,hdeg,hsize⟩ := hp j
    have hdeg' : (p j).totalDegree ≤ L := hdeg.trans (le_max_right ..)
    refine ⟨undo_mem a σ A _ hm,(undo_degree ..).trans hdeg', (frozen_cost a σ _ hdeg').trans ?_⟩
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsize (pow_nonneg (inv_nonneg.mpr σ.property.1.le) _))
      (Real.sqrt_nonneg _)
  · simpa only [pull_undo] using hs

end AD470.AffineLift
