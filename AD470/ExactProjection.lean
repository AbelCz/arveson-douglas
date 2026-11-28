import AD470.DABlockShift
import Mathlib.Analysis.InnerProductSpace.l2Space

noncomputable section
open scoped ENNReal BigOperators InnerProductSpace Topology
namespace AD470.PrivateAmbient
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)]

def packets (K : ∀ n, Submodule ℂ (E n)) : Submodule ℂ (lp E 2) :=
  Submodule.span ℂ (Set.range (fun w : Σ n, K n => lp.single 2 w.1 w.2.val))

omit [∀ n, InnerProductSpace ℂ (E n)] in
theorem continuous_coordinate (n : ℕ) : Continuous (fun x : lp E 2 => x n) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  exact lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞) ≠ 0) (x-y) n

theorem mem_closed_packets (K : ∀ n, Submodule ℂ (E n))
    (hc : ∀ n, IsClosed (K n : Set (E n))) (x : lp E 2) :
    x ∈ (packets K).topologicalClosure ↔ ∀ n, x n ∈ K n := by
  let S : Submodule ℂ (lp E 2) :=
    { carrier := { x | ∀ n, x n ∈ K n }
      zero_mem' := fun n => (K n).zero_mem
      add_mem' := fun hx hy n => (K n).add_mem (hx n) (hy n)
      smul_mem' := fun c _ hx n => (K n).smul_mem c (hx n) }
  constructor
  · have hs : IsClosed (S : Set (lp E 2)) := by
      change IsClosed { x : lp E 2 | ∀ n, x n ∈ K n }
      rw [show { x : lp E 2 | ∀ n, x n ∈ K n } =
        ⋂ n, (fun x : lp E 2 => x n) ⁻¹' (K n : Set (E n)) by ext; simp]
      exact isClosed_iInter fun n => (hc n).preimage (continuous_coordinate n)
    have hle : packets K ≤ S := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨n,y⟩,rfl⟩ m
      by_cases h : m=n
      · subst m
        simpa only [lp.single_apply_self] using y.property
      · rw [lp.single_apply_ne _ _ _ h]
        exact (K m).zero_mem
    exact fun hx => (packets K).topologicalClosure_minimal hle hs hx
  · intro hx
    have hs := lp.hasSum_single (p := (2:ℝ≥0∞)) (by norm_num) x
    apply (packets K).isClosed_topologicalClosure.mem_of_tendsto hs
    apply Filter.Eventually.of_forall
    intro t
    apply (packets K).le_topologicalClosure
    apply (packets K).sum_mem
    intro n _
    exact Submodule.subset_span ⟨⟨n,⟨x n,hx n⟩⟩,rfl⟩

theorem mem_packets_orthogonal (K : ∀ n, Submodule ℂ (E n))
    (x : lp E 2) : x ∈ (packets K)ᗮ ↔ ∀ n, x n ∈ (K n)ᗮ := by
  constructor
  · intro hx n
    rw [(K n).mem_orthogonal]
    intro y hy
    have hm : lp.single 2 n y ∈ packets K := Submodule.subset_span ⟨⟨n,⟨y,hy⟩⟩,rfl⟩
    exact (lp.inner_single_left (𝕜 := ℂ) n y x).symm.trans
      (Submodule.inner_right_of_mem_orthogonal hm hx)
  · intro hx
    rw [(packets K).mem_orthogonal]
    intro y hy
    refine Submodule.span_induction (p := fun w _ => ⟪w,x⟫_ℂ = 0) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨⟨n,z⟩,rfl⟩
      rw [lp.inner_single_left]
      exact Submodule.inner_right_of_mem_orthogonal z.property (hx n)
    · simp
    · intro a b _ _ ha hb
      rw [inner_add_left,ha,hb,add_zero]
    · intro c a _ ha
      rw [inner_smul_left,ha,mul_zero]
#print axioms mem_closed_packets
#print axioms mem_packets_orthogonal
end AD470.PrivateAmbient

namespace AD470.DAGrade
open MvPolynomial
open scoped ENNReal BigOperators InnerProductSpace
variable {d : ℕ}

def polynomialVector (f : Poly d) : lp (H d) 2 :=
  ∑ n ∈ Finset.range (f.totalDegree+1), lp.single 2 n (repr d n f)

theorem repr_component (f : Poly d) (n : ℕ) :
    repr d n (homogeneousComponent n f) = repr d n f := by
  ext a
  rw [repr_apply,repr_apply,coeff_homogeneousComponent,if_pos ((mem_indices _ _).mp a.property)]

theorem polynomialVector_coord (f : Poly d) (n : ℕ) : polynomialVector f n = repr d n f := by
  classical
  simp only [polynomialVector, lp.coeFn_sum, Finset.sum_apply, lp.single_apply]
  rw [Finset.sum_pi_single]
  split_ifs with h
  · rfl
  · rw [← repr_component]
    have he : f.totalDegree < n := Nat.lt_of_succ_le (Nat.le_of_not_gt (fun hh => h (Finset.mem_range.mpr hh)))
    rw [homogeneousComponent_eq_zero n f he,map_zero]

theorem polynomialVector_of_hom (f : Poly d) (n : ℕ) (h : f.IsHomogeneous n) :
    polynomialVector f = lp.single 2 n (repr d n f) := by
  apply lp.ext
  funext m
  rw [polynomialVector_coord]
  by_cases he : m=n
  · subst m
    rw [lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ he]
    ext a
    rw [repr_apply, h.coeff_eq_zero (by intro hh; exact he (((mem_indices _ _).mp a.property).symm.trans hh)),
      mul_zero]
    rfl

def polynomialIdealSpan (I : Ideal (Poly d)) : Submodule ℂ (lp (H d) 2) :=
  Submodule.span ℂ (polynomialVector '' (I : Set (Poly d)))

theorem polynomialIdealSpan_eq_packets (I : Ideal (Poly d)) (hI : Graded I) :
    polynomialIdealSpan I = AD470.PrivateAmbient.packets (idealBlock I) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨f,hf,rfl⟩
    apply (AD470.PrivateAmbient.packets (idealBlock I)).sum_mem
    intro n _
    have hg := hI f hf n
    have he : repr d n f ∈ idealBlock I n := by
      rw [← repr_component]
      exact repr_mem I n _ hg (homogeneousComponent_isHomogeneous n f)
    exact Submodule.subset_span (Set.mem_range_self (⟨n,⟨repr d n f,he⟩⟩ : Σ n, idealBlock I n))
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨n,y⟩,rfl⟩
    obtain ⟨f,⟨hf,hh⟩,he⟩ := y.property
    apply Submodule.subset_span
    exact ⟨f,hf,(polynomialVector_of_hom f n hh).trans (congrArg (lp.single 2 n) he)⟩

theorem polynomialIdealClosure_exact (I : Ideal (Poly d)) (hI : Graded I) (x : lp (H d) 2) :
    x ∈ (polynomialIdealSpan I).topologicalClosure ↔ ∀ n, x n ∈ idealBlock I n := by
  rw [polynomialIdealSpan_eq_packets I hI]
  exact AD470.PrivateAmbient.mem_closed_packets (idealBlock I) (fun n => (idealBlock I n).closed_of_finiteDimensional) x
#print axioms polynomialIdealClosure_exact
end AD470.DAGrade

namespace AD470.PrivateAmbient
open scoped ENNReal BigOperators InnerProductSpace
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)]
  [∀ n, CompleteSpace (E n)]

theorem closure_orthogonal (K : Submodule ℂ (lp E 2)) : K.topologicalClosureᗮ = Kᗮ := by
  apply le_antisymm (Submodule.orthogonal_le K.le_topologicalClosure)
  rw [← K.orthogonal_orthogonal_eq_closure]
  exact Submodule.le_orthogonal_orthogonal Kᗮ

abbrev orthFamily (K : ∀ n, Submodule ℂ (E n)) (n : ℕ) := ↥((K n)ᗮ)

def includeOrth (K : ∀ n, Submodule ℂ (E n)) (x : lp (orthFamily K) 2) : lp E 2 :=
  ⟨fun n => (x n).val, by
    apply memℓp_gen
    exact (lp.memℓp x).summable (by norm_num : 0 < (2:ℝ≥0∞).toReal)⟩

def restrictOrth (K : ∀ n, Submodule ℂ (E n)) (x : ↥((packets K).topologicalClosureᗮ)) :
    lp (orthFamily K) 2 := by
  have hx : x.val ∈ (packets K)ᗮ :=
    Submodule.orthogonal_le (packets K).le_topologicalClosure x.property
  let v (n : ℕ) : orthFamily K n :=
    ⟨x.val n,(mem_packets_orthogonal K x.val).mp hx n⟩
  refine ⟨v, memℓp_gen ?_⟩
  exact (lp.memℓp x.val).summable (by norm_num : 0 < (2:ℝ≥0∞).toReal)

def orthogonalPacketsEquiv (K : ∀ n, Submodule ℂ (E n)) :
    lp (orthFamily K) 2 ≃ₗᵢ[ℂ] ↥((packets K).topologicalClosureᗮ) where
  toFun x := ⟨includeOrth K x, by
    rw [closure_orthogonal]
    exact (mem_packets_orthogonal K _).mpr fun n => (x n).property⟩
  invFun := restrictOrth K
  left_inv := by
    intro x
    apply lp.ext
    funext n
    exact Subtype.ext rfl
  right_inv := by
    intro x
    apply Subtype.ext
    apply lp.ext
    funext n
    rfl
  map_add' := by
    intros
    apply Subtype.ext
    apply lp.ext
    funext n
    rfl
  map_smul' := by
    intros
    apply Subtype.ext
    apply lp.ext
    funext n
    rfl
  norm_map' := by
    intro x
    change ‖includeOrth K x‖ = ‖x‖
    have hsq : ‖includeOrth K x‖ ^ (2:ℝ) = ‖x‖ ^ (2:ℝ) := by
      have ht : (2:ℝ≥0∞).toReal = 2 := by norm_num
      rw [← ht,lp.norm_rpow_eq_tsum (by norm_num),lp.norm_rpow_eq_tsum (by norm_num)]
      rfl
    rw [Real.rpow_two,Real.rpow_two] at hsq
    nlinarith [norm_nonneg (includeOrth K x),norm_nonneg x]

theorem orthogonalPacketsEquiv_apply (K : ∀ n, Submodule ℂ (E n)) (x : lp (orthFamily K) 2)
    (n : ℕ) : (orthogonalPacketsEquiv K x).val n = (x n).val := rfl

#print axioms orthogonalPacketsEquiv
end AD470.PrivateAmbient

namespace AD470.DAGrade
open scoped ENNReal InnerProductSpace
variable {d : ℕ}

def exactQuotientIso (I : Ideal (Poly d)) (hI : Graded I) :
    lp (fun n => ↥(quotientBlock I n)) 2 ≃ₗᵢ[ℂ] ↥((polynomialIdealSpan I).topologicalClosureᗮ) := by
  rw [polynomialIdealSpan_eq_packets I hI]
  exact AD470.PrivateAmbient.orthogonalPacketsEquiv (idealBlock I)
#print axioms exactQuotientIso
end AD470.DAGrade

namespace AD470.PrivateAmbient
open scoped ENNReal InnerProductSpace
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)]
  [∀ n, CompleteSpace (E n)]

abbrev ambientQ (K : ∀ n, Submodule ℂ (E n)) := (packets K).topologicalClosureᗮ

theorem quotient_proj_coord (K : ∀ n, Submodule ℂ (E n)) (x : lp E 2) (n : ℕ) :
    (orthogonalPacketsEquiv K).symm ((ambientQ K).orthogonalProjection x) n =
      ((K n)ᗮ).orthogonalProjection (x n) := by
  apply ext_inner_left ℂ
  intro y
  let w0 := lp.single 2 n y.val
  have hw : w0 ∈ ambientQ K := by
    rw [show ambientQ K = (packets K)ᗮ from closure_orthogonal (packets K)]
    apply (mem_packets_orthogonal K _).mpr
    intro m
    by_cases hm : m=n
    · subst m
      simpa only [w0,lp.single_apply_self] using y.property
    · change lp.single 2 n y.val m ∈ (K m)ᗮ
      rw [lp.single_apply_ne _ _ _ hm]
      exact ((K m)ᗮ).zero_mem
  let w : ambientQ K := ⟨w0,hw⟩
  have h := Submodule.inner_orthogonalProjection_eq_of_mem_left (𝕜 := ℂ) (ambientQ K) w x
  change ⟪lp.single 2 n y.val, ((ambientQ K).orthogonalProjection x).val⟫_ℂ =
    ⟪lp.single 2 n y.val,x⟫_ℂ at h
  rw [lp.inner_single_left,lp.inner_single_left] at h
  calc
    _ = ⟪y.val,x n⟫_ℂ := h
    _ = _ := (Submodule.inner_orthogonalProjection_eq_of_mem_left (𝕜 := ℂ) ((K n)ᗮ) y (x n)).symm
def ambientCompression (K : ∀ n, Submodule ℂ (E n))
    (T : lp E 2 →L[ℂ] lp E 2) : ambientQ K →L[ℂ] ambientQ K :=
  (ambientQ K).orthogonalProjection ∘L T ∘L (ambientQ K).subtypeL

theorem actual_compression_conjugacy (K : ∀ n, Submodule ℂ (E n))
    (A : ∀ n, E n →L[ℂ] E (n+1)) (T : lp E 2 →L[ℂ] lp E 2)
    (U : lp (orthFamily K) 2 →L[ℂ] lp (orthFamily K) 2)
    (hT0 : ∀ x, T x 0 = 0) (hT : ∀ x n, T x (n+1) = A n (x n))
    (hU0 : ∀ x, U x 0 = 0)
    (hU : ∀ x n, U x (n+1) = ((K (n+1))ᗮ).orthogonalProjection (A n (x n).val))
    (x : lp (orthFamily K) 2) :
    (orthogonalPacketsEquiv K).symm
      (ambientCompression K T (orthogonalPacketsEquiv K x)) = U x := by
  apply lp.ext
  funext n
  change ((orthogonalPacketsEquiv K).symm
    ((ambientQ K).orthogonalProjection (T (orthogonalPacketsEquiv K x).val))) n = _
  rw [quotient_proj_coord]
  cases n with
  | zero => rw [hT0,hU0,map_zero]
  | succ n => rw [hT,hU,orthogonalPacketsEquiv_apply]

#print axioms actual_compression_conjugacy
#print axioms quotient_proj_coord
end AD470.PrivateAmbient
