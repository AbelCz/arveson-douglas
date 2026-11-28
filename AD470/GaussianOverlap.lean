import AD470.GaussianSubmean
import AD470.DolbeaultMollify
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Order.Chebyshev

/-! Overlap bounds for scalar Gaussian input and local patch energies. -/
noncomputable section
open MeasureTheory Set Metric
open scoped BigOperators ENNReal
namespace AD470.GaussianOverlap
open GaussianTwist GaussianSubmean
variable {ι X : Type*} {d : ℕ}

/-- Every finite family containing a common point has at most N members.
The definition also applies to arbitrary, possibly infinite, index types. -/
def Overlap (U : ι → Set X) (N : ℕ) : Prop :=
  ∀ (s : Finset ι) (x : X), (∀ i ∈ s, x ∈ U i) → s.card ≤ N

/-- Repeating a center K times, for example to index its incident tuples,
multiplies its overlap bound by at most K. -/
theorem overlap_reindex {κ : Type*} (U : ι → Set X) (N : ℕ) (hN : Overlap U N)
    (c : κ → ι) (K : ℕ) (hc : ∀ (s : Finset κ) i, (∀ j ∈ s, c j = i) → s.card ≤ K) :
    Overlap (fun j => U (c j)) (K*N) := by
  classical
  intro s x hs
  refine (Finset.card_le_mul_card_image s K (fun i _ =>
    hc _ i (fun j hj => (Finset.mem_filter.mp hj).2))).trans ?_
  refine Nat.mul_le_mul_left K (hN (s.image c) x ?_)
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  exact hs _ hj

/-- A single finite net in the centered ball controls every translate
and every family with the specified lower spacing. -/
theorem separated_overlap (d : ℕ) (R δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ {ι : Type*} (a : ι → E d),
      (∀ i j, i ≠ j → δ ≤ dist (a i) (a j)) → Overlap (fun i => ball (a i) R) N := by
  classical
  obtain ⟨B, _, hB, hcover⟩ := (isCompact_closedBall (0 : E d) R).finite_cover_balls (half_pos hδ)
  refine ⟨hB.toFinset.card, ?_⟩
  intro ι a hsep s x hs
  have hex (i : s) : ∃ b : hB.toFinset, dist (a i - x) (b : E d) < δ/2 := by
    have hdist : dist x (a i) < R := hs _ i.2
    have hball : a i - x ∈ closedBall (0 : E d) R := by
      simpa [Metric.mem_closedBall,dist_eq_norm] using
        (show dist (a i) x ≤ R from (dist_comm x (a i) ▸ hdist).le)
    obtain ⟨b,hb,hw⟩ := Set.mem_iUnion₂.mp (hcover hball)
    exact ⟨⟨b,hB.mem_toFinset.mpr hb⟩,hw⟩
  let b (i : s) := (hex i).choose
  have hb (i : s) : dist (a i - x) (b i : E d) < δ/2 := (hex i).choose_spec
  apply Finset.card_le_card_of_injective (f := b)
  intro i j hij
  by_contra hne
  have hl := hsep i j (fun h => hne (Subtype.ext h))
  have ht := dist_triangle (a i-x) (b i : E d) (a j-x)
  have h₁ := hb i
  have h₂ := hb j
  rw [← hij] at h₂
  rw [dist_sub_right,dist_comm (b i : E d)] at ht
  linarith

section Measure
variable [MeasurableSpace X] (μ : Measure X)

/-- Integrating the pointwise multiplicity weighted by a nonnegative
integrable density bounds every finite sum of its local masses. -/
theorem sum_local_mass (U : ι → Set X) (hm : ∀ i, MeasurableSet (U i)) (N : ℕ)
    (hN : Overlap U N) (g : X → ℝ) (hg : Integrable g μ) (hpos : ∀ x, 0 ≤ g x)
    (s : Finset ι) :
    (∑ i ∈ s, ∫ x in U i, g x ∂μ) ≤ N * ∫ x, g x ∂μ := by
  classical
  simp_rw [← integral_indicator (hm _)]
  rw [← integral_finset_sum s (fun i _ => hg.indicator (hm i)), ← integral_const_mul]
  apply integral_mono (integrable_finset_sum _ fun i _ => hg.indicator (hm i)) (hg.const_mul _)
  intro x
  let T := s.filter (fun i => x ∈ U i)
  have hn : T.card ≤ N := hN T x (fun _ hi => (Finset.mem_filter.mp hi).2)
  have he : (∑ i ∈ s, (U i).indicator g x) = T.card * g x := by
    simp only [Set.indicator_apply, ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,T]
  change (∑ i ∈ s, (U i).indicator g x) ≤ (N : ℝ) * g x
  rw [he]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (hpos x)

end Measure

/-- The local scalar input used at a lattice center. -/
def input (p : Poly d) (a : E d) (η : ℝ) : ℝ :=
  (localSup (fun z => MvPolynomial.eval (fun i => z i) p) a (1+2*η))^2

/-- Bounds any finite partial sum of the squared local input suprema. -/
theorem polynomial_sum (a : ι → E d) (η : ℝ) (hη : 0 ≤ η) (N : ℕ)
    (hN : Overlap (fun i => ball (a i) (2+2*η)) N) (p : Poly d) (s : Finset ι) :
    (∑ i ∈ s, input p (a i) η) ≤ Real.exp 1 * (d.factorial : ℝ) * N * fockSq p := by
  let e := WithLp.equiv 2 (Fin d → ℂ)
  let U (i : ι) := e '' ball (a i) (2+2*η)
  have hm (i : ι) : MeasurableSet (U i) := by
    let E' := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℂ)
    exact (E'.toHomeomorph.isOpenMap _ isOpen_ball).measurableSet
  have hU : Overlap U N := by
    intro T z hz
    apply hN T (e.symm z)
    intro i hi
    obtain ⟨w,hw,hwz⟩ := hz i hi
    simpa only [← hwz,e.symm_apply_apply] using hw
  let g (z : Fin d → ℂ) := ‖MvPolynomial.eval z p‖^2
  have hi : Integrable g (GaussianMoments.gaussian d) := by
    simpa only [g,← Complex.normSq_eq_norm_sq] using GaussianMoments.integrable_polynomial_square p
  have he : (∫ z, g z ∂GaussianMoments.gaussian d) = fockSq p := by
    simpa only [g,← Complex.normSq_eq_norm_sq] using GaussianMoments.fock_integral p
  calc
    _ ≤ ∑ i ∈ s, (Real.exp 1 * (d.factorial : ℝ)) * ∫ z in U i, g z ∂GaussianMoments.gaussian d :=
      Finset.sum_le_sum fun i _ => polynomial_local_sup p (a i) hη
    _ ≤ Real.exp 1 * (d.factorial : ℝ) * (N * ∫ z, g z ∂GaussianMoments.gaussian d) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_local_mass _ U hm N hU g hi (fun _ => sq_nonneg _) s) (by positivity)
    _ = _ := by rw [he]; ring

theorem polynomial_tsum (a : ι → E d) (η : ℝ) (hη : 0 ≤ η) (N : ℕ)
    (hN : Overlap (fun i => ball (a i) (2+2*η)) N) (p : Poly d) :
    Summable (fun i => input p (a i) η) ∧
      (∑' i, input p (a i) η) ≤ Real.exp 1 * (d.factorial : ℝ) * N * fockSq p := by
  have hb := polynomial_sum a η hη N hN p
  have hs := summable_of_sum_le (fun i => sq_nonneg _) hb
  exact ⟨hs,hs.tsum_le_of_sum_le hb⟩

theorem separated_polynomial_tsum (d : ℕ) (δ η : ℝ) (hδ : 0 < δ) (hη : 0 ≤ η) :
    ∃ N : ℕ, ∀ {ι : Type*} (a : ι → E d), (∀ i j, i ≠ j → δ ≤ dist (a i) (a j)) →
      ∀ p : Poly d, Summable (fun i => input p (a i) η) ∧
        (∑' i, input p (a i) η) ≤ Real.exp 1 * (d.factorial : ℝ) * N * fockSq p := by
  obtain ⟨N,hN⟩ := separated_overlap d (2+2*η) δ hδ
  exact ⟨N,fun a ha p => polynomial_tsum a η hη N (hN a ha) p⟩

theorem finite_active (S : ι → Set X) (M : ℕ) (hM : Overlap S M) (x : X) :
    {i | x ∈ S i}.Finite := by
  by_contra hinf
  obtain ⟨s,hs,hc⟩ := Set.Infinite.exists_subset_card_eq hinf (M+1)
  have := hM s x (fun _ hi => hs hi)
  omega

private theorem size_sum (I : Ideal (Poly d)) (L r : ℕ) (x : ProductKernel.Coord d)
    (u : ι → GraphCore.Coeff I L r) (s : Finset ι) :
    GraphCore.size I L r x (∑ i ∈ s, u i) ≤ ∑ i ∈ s, GraphCore.size I L r x (u i) := by
  simp only [GraphCore.size,ProductKernel.length,← FrozenIsometry.change_norm,map_sum,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le ..) (Real.exp_pos _).le

/-- Actual global moving energy of a locally finite sum of coefficient
fields. Patch energies are bounded by the squared Gaussian local input.
M controls the number of active summands and V controls their support volumes. -/
theorem moving_patch_energy [Countable ι] (I : Ideal (Poly d)) (L r : ℕ)
    (a : ι → E d) (η : ℝ) (hη : 0 ≤ η) (N : ℕ)
    (hN : Overlap (fun i => ball (a i) (2+2*η)) N) (p : Poly d)
    (S : ι → Set (ProductKernel.Coord d)) (hm : ∀ i, MeasurableSet (S i))
    (M : ℕ) (hM : Overlap S M) (V C : ℝ) (hV : 0 ≤ V) (hC : 0 ≤ C)
    (hvol : ∀ i, ProductKernel.flat d (S i) ≤ ENNReal.ofReal V)
    (u : ι → ProductKernel.Coord d → GraphCore.Coeff I L r)
    (hs : ∀ i x, x ∉ S i → u i x = 0)
    (hlocal : ∀ i x, x ∈ S i → (GraphCore.size I L r x (u i x))^2 ≤ C * input p (a i) η) :
    (∫⁻ x, ENNReal.ofReal (GraphCore.sq I L r (fun z => ∑' i, u i z) x) ∂ProductKernel.flat d) ≤
      ENNReal.ofReal ((M:ℝ) * C * V * (Real.exp 1 * (d.factorial : ℝ) * N * fockSq p)) := by
  classical
  let K : ℝ := (M:ℝ) * C
  have hK : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) hC
  let g (i : ι) := input p (a i) η
  have hg (i : ι) : 0 ≤ g i := sq_nonneg _
  let F (i : ι) := (S i).indicator (fun _ => ENNReal.ofReal (K * g i))
  have hp (x : ProductKernel.Coord d) :
      ENNReal.ofReal (GraphCore.sq I L r (fun z => ∑' i, u i z) x) ≤ ∑' i, F i x := by
    let hfin := finite_active S M hM x
    let T := hfin.toFinset
    have hmem (i : ι) : i ∈ T ↔ x ∈ S i := hfin.mem_toFinset
    have hcard := hM T x fun i hi => (hmem i).mp hi
    have ht : (∑' i, u i x) = ∑ i ∈ T, u i x :=
      tsum_eq_sum fun i hi => hs i x (fun h => hi ((hmem i).mpr h))
    have he : GraphCore.sq I L r (fun z => ∑' i, u i z) x ≤ ∑ i ∈ T, K * g i := by
      change (GraphCore.size I L r x (∑' i, u i x))^2 ≤ _
      rw [ht]
      calc
        _ ≤ (∑ i ∈ T, GraphCore.size I L r x (u i x))^2 :=
          pow_le_pow_left₀ (GraphCore.size_nonneg ..) (size_sum I L r x _ T) 2
        _ ≤ (T.card:ℝ) * ∑ i ∈ T, (GraphCore.size I L r x (u i x))^2 :=
          sq_sum_le_card_mul_sum_sq
        _ ≤ (M:ℝ) * ∑ i ∈ T, C * g i :=
          mul_le_mul (Nat.cast_le.mpr hcard)
            (Finset.sum_le_sum fun i hi => hlocal i x ((hmem i).mp hi))
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
        _ = _ := by simp only [Finset.mul_sum,K,mul_assoc]
    refine (ENNReal.ofReal_le_ofReal he).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg hK (hg i))]
    refine le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum (s := T) (f := fun i => F i x))
    exact Finset.sum_congr rfl fun i hi => (Set.indicator_of_mem ((hmem i).mp hi) (fun _ => ENNReal.ofReal (K * g i))).symm
  obtain ⟨hsum,hbound⟩ := polynomial_tsum a η hη N hN p
  calc
    _ ≤ ∫⁻ x, ∑' i, F i x ∂ProductKernel.flat d := lintegral_mono hp
    _ = ∑' i, ENNReal.ofReal (K * g i) * ProductKernel.flat d (S i) := by
      rw [lintegral_tsum (fun i => (measurable_const.indicator (hm i)).aemeasurable)]
      simp only [F,lintegral_indicator_const (hm _)]
    _ ≤ ∑' i, ENNReal.ofReal (K * g i) * ENNReal.ofReal V :=
      ENNReal.tsum_le_tsum fun i => mul_le_mul_left' (hvol i) _
    _ = ENNReal.ofReal (K * V * ∑' i, g i) := by
      have hterm i : ENNReal.ofReal (K * g i) * ENNReal.ofReal V =
          ENNReal.ofReal (K*V) * ENNReal.ofReal (g i) := by
        rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_mul hK, mul_right_comm]
      simp_rw [hterm]
      rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg hg hsum,
        ENNReal.ofReal_mul (mul_nonneg hK hV)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hbound (mul_nonneg hK hV))

/-- Haar translation and compactness give one support-volume bound on
every translated Euclidean ball in the ordinary coefficient coordinates. -/
theorem uniform_support_volume (d : ℕ) (R : ℝ) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ (a : E d) (S : Set (ProductKernel.Coord d)),
      S ⊆ (WithLp.equiv 2 (Fin d → ℂ)) '' ball a R →
        ProductKernel.flat d S ≤ ENNReal.ofReal V := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℂ)
  let K := e '' closedBall (0 : E d) R
  haveI := DolbeaultMollify.flatHaar d
  have hK : IsCompact K := (isCompact_closedBall _ _).image e.continuous
  refine ⟨(ProductKernel.flat d K).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro a S hS
  rw [ENNReal.ofReal_toReal hK.measure_lt_top.ne]
  calc
    _ ≤ ProductKernel.flat d ((fun z => -(e a) + z) ⁻¹' K) := by
      refine measure_mono fun z hz => ?_
      obtain ⟨v,hv,rfl⟩ := hS hz
      refine ⟨v-a, ?_, ?_⟩
      · change dist (v-a) 0 ≤ R
        simpa only [dist_zero_right,← dist_eq_norm] using (mem_ball.mp hv).le
      · change e (v-a) = -(e a) + e v
        rw [map_sub,sub_eq_add_neg,add_comm]
    _ = _ := measure_preimage_add _ _ _

/-- With measurable patch fields the sum defines a genuine integrable
moving energy. The constant is fixed before the family and the polynomial. -/
theorem separated_patch_integral (d : ℕ) (δ η C : ℝ) (hδ : 0 < δ)
    (hη : 0 ≤ η) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ι : Type*} [Countable ι] (a : ι → E d),
      (∀ i j, i ≠ j → δ ≤ dist (a i) (a j)) →
      ∀ (I : Ideal (Poly d)) (L r : ℕ) (p : Poly d) (S : ι → Set (ProductKernel.Coord d)),
      (∀ i, MeasurableSet (S i)) →
      (∀ i, S i ⊆ (WithLp.equiv 2 (Fin d → ℂ)) '' ball (a i) η) →
      ∀ u : ι → ProductKernel.Coord d → GraphCore.Coeff I L r, (∀ i, Measurable (u i)) →
      (∀ i x, x ∉ S i → u i x = 0) →
      (∀ i x, x ∈ S i → (GraphCore.size I L r x (u i x))^2 ≤ C * input p (a i) η) →
      let g := GraphCore.sq I L r (fun x => ∑' i, u i x)
      Integrable g (ProductKernel.flat d) ∧
        (∫ x, g x ∂ProductKernel.flat d) ≤ B * fockSq p := by
  classical
  obtain ⟨N,hN⟩ := separated_overlap d (2+2*η) δ hδ
  obtain ⟨V,hV,hball⟩ := uniform_support_volume d η
  let B := (N : ℝ)*C*V*(Real.exp 1*(d.factorial : ℝ)*N)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B,hB,?_⟩
  intro ι _ a hsep I L r p S hm hS u hu hzero hlocal g
  have hlarge := hN a hsep
  let e := WithLp.equiv 2 (Fin d → ℂ)
  have hsmall : Overlap S N := by
    intro s x hs
    apply hlarge s (e.symm x)
    intro i hi
    obtain ⟨w,hw,hwx⟩ := hS i (hs i hi)
    change e w = x at hwx
    rw [← hwx,e.symm_apply_apply]
    exact (mem_ball.mp hw).trans (by linarith)
  have henergy := moving_patch_energy I L r a η hη N hlarge p S hm N hsmall V C hV hC
    (fun i => hball (a i) (S i) (hS i)) u hzero hlocal
  have hbound : (∫⁻ x, ENNReal.ofReal (g x) ∂ProductKernel.flat d) ≤ ENNReal.ofReal (B * fockSq p) := by
    convert henergy using 2 <;> dsimp [B] <;> ring
  have hfinite := hbound.trans_lt ENNReal.ofReal_lt_top
  have hmSum : Measurable (fun x => ∑' i, u i x) := by
    apply measurable_of_tendsto_metrizable' (f := fun T : Finset ι => fun x => ∑ i ∈ T, u i x)
      Filter.atTop (fun T => Finset.measurable_sum T (fun i _ => hu i))
    apply tendsto_pi_nhds.mpr
    intro x
    exact (summable_of_ne_finset_zero (s := (finite_active S N hsmall x).toFinset)
      (fun i hi => hzero i x (fun hx => hi ((finite_active S N hsmall x).mem_toFinset.mpr hx)))).hasSum
  have hmg : Measurable g :=
    (((GraphCore.size_continuous I L r).measurable.comp (measurable_id.prodMk hmSum))).pow_const 2
  have hpos : 0 ≤ᵐ[ProductKernel.flat d] g := Filter.Eventually.of_forall (fun _ => sq_nonneg _)
  refine ⟨⟨hmg.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hpos).2 hfinite⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hpos hmg.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofReal (mul_nonneg hB (fockSq_nonneg p))] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound

end AD470.GaussianOverlap
