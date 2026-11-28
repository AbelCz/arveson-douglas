import AD470.LocalKernelBase
import AD470.WienerMatrix

noncomputable section
open scoped BigOperators Matrix
namespace AD470.FrameParameters
open LocalKernel WienerRing WienerMatrix PowerSeriesWiener

variable {k m b s : ℕ}

def restrictionLinear (r : Radius) : Taylor k →ₗ[ℂ] Taylor k where
  toFun := restriction r
  map_add' := (restrictHom k r).map_add
  map_smul' z f := by
    apply WienerRing.ext
    intro a
    simp only [RingHom.id_apply,coeff_restriction,LocalKernel.coeff_smul]
    ring

theorem restrict_size (r : Radius) (f : Taylor k) : size (restriction r f) ≤ size f := by
  rw [show size (restriction r f) = _ from size_restriction r f]
  have hs := abs_coeff (restriction r f)
  apply Summable.tsum_le_tsum _ _ (abs_coeff f)
  · intro a
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ r.property.1.le r.property.2)
  · simpa only [WienerConvolution.AbsolutelySummable,coeff_restriction,norm_mul,norm_pow,Complex.norm_real,
      Real.norm_of_nonneg r.property.1.le,mul_comm (r.val ^ _) _] using hs

def ratio (a r : Radius) (h : a ≤ r) : Radius :=
  ⟨a.val/r.val, div_pos a.property.1 r.property.1, (div_le_one r.property.1).mpr h⟩

theorem restrict_twice (a r : Radius) (h : a ≤ r) (f : Taylor k) :
    restriction (ratio a r h) (restriction r f) = restriction a f := by
  apply WienerRing.ext
  intro t
  simp only [coeff_restriction,ratio,Complex.ofReal_div,← mul_assoc,← mul_pow]
  rw [div_mul_cancel₀ _ (by exact_mod_cast r.property.1.ne')]

theorem vector_restrict_size (r : Radius) (H : Fin s → Taylor k) :
    LocalKernel.vectorSize (restriction r ∘ H) ≤ LocalKernel.vectorSize H :=
  Finset.sum_le_sum fun i _ => restrict_size r (H i)

/-- A frame still represents the same input after any further common shrink. -/
theorem frame_mono {A : Matrix (Fin b) (Fin s) (Poly k)} {L N L' N' : ℕ} {C C' : ℝ}
    {r a : Radius} (hf : HasFrame A L N C r) (hL : L ≤ L') (hN : N ≤ N') (hC : C ≤ C')
    (ha : a ≤ r) : HasFrame A L' N' C' a := by
  obtain ⟨n,hn,P,hAP,hdeg,hcol,T,hT⟩ := hf
  let q := ratio a r ha
  let S : (Fin n → Taylor k) →ₗ[ℂ] (Fin n → Taylor k) :=
    LinearMap.pi fun i => (restrictionLinear q).comp (LinearMap.proj i)
  refine ⟨n,hn.trans hN,P,hAP,fun i j => (hdeg i j).trans hL,fun j => (hcol j).trans hC,
    S.comp T,?_⟩
  intro H
  obtain ⟨hbound,he⟩ := hT H
  constructor
  · exact (vector_restrict_size q (T H)).trans (hbound.trans (mul_le_mul_of_nonneg_right hC
      (Finset.sum_nonneg fun i _ => size_nonneg (H.val i))))
  · let M := P.map ((restrictHom k r).comp (ofPolynomial (Fin k)))
    have hm : M.map (restrictHom k q) = P.map ((restrictHom k a).comp (ofPolynomial (Fin k))) :=
      Matrix.ext fun i j => restrict_twice a r ha _
    funext i
    have hv := (restrictHom k q).map_mulVec M (T H) i
    rw [show M.mulVec (T H) = restriction r ∘ H.val from he,hm] at hv
    exact hv.symm.trans (restrict_twice a r ha _)

private abbrev rankOf (A : Matrix (Fin b) (Fin s) (Poly k)) :=
  (A.map (algebraMap _ (FractionRing (Poly k)))).rank

/-- Take one common set of parameters over the finitely many rational nullities.
The zero-nullity case uses the empty frame. -/
theorem uniform_from_positive_nullities
    (hc : ∀ h : Fin s, ∃ L N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ r : Radius,
      ∀ A : Matrix (Fin b) (Fin s) (Poly k), (∀ i j, (A i j).totalDegree ≤ m) →
        (A.map (algebraMap _ (FractionRing (Poly k)))).rank + (h.val+1)=s →
        HasFrame A L N C r) : UniformClaim k m b s := by
  let cover (t : ℕ) := ∃ L N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ r : Radius,
    ∀ A : Matrix (Fin b) (Fin s) (Poly k), (∀ i j, (A i j).totalDegree ≤ m) →
      s ≤ rankOf A + t → HasFrame A L N C r
  have hall (t : ℕ) (ht : t ≤ s) : cover t := by
    induction t with
    | zero =>
      refine ⟨0,s,1,zero_le_one,unitRadius,?_⟩
      intro A _ h
      apply full_column_rank A
      exact le_antisymm (by simpa using (A.map (algebraMap _ (FractionRing (Poly k)))).rank_le_card_width)
        (by simpa [rankOf] using h)
    | succ t ih =>
      obtain ⟨L,N,C,hC,r,hold⟩ := ih (by omega)
      obtain ⟨L',N',C',_,r',hnew⟩ := hc ⟨t,ht⟩
      refine ⟨max L L',max N N',max C C',hC.trans (le_max_left ..),min r r',?_⟩
      intro A hA hr
      by_cases h : s ≤ rankOf A + t
      · exact frame_mono (hold A hA h) (le_max_left ..) (le_max_left ..)
          (le_max_left ..) (min_le_left ..)
      · have he : rankOf A + (t+1) = s := by omega
        exact frame_mono (hnew A hA he) (le_max_right ..) (le_max_right ..)
          (le_max_right ..) (min_le_right ..)
  obtain ⟨L,N,C,hC,r,hs⟩ := hall s le_rfl
  exact ⟨L,N,C,hC,r,fun A hA => hs A hA (by omega)⟩

end AD470.FrameParameters
