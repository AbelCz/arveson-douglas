import AD470.JetTransport
import AD470.JetEmbedding

/-! Gaussian norms on the actual nested-polynomial realization of the fixed
finite complex. Each added slot is resolved into finitely many scalar
coefficient functionals on the existing coordinate space. -/

noncomputable section
open scoped BigOperators Matrix
namespace AD470.FrozenTransport

open MvPolynomial JetTransport FixedComplex
open JetEmbedding (Realization adjoin extend frozen)
variable {k s : ℕ}

private def box (k L : ℕ) : Finset (Fin k →₀ ℕ) :=
  Finset.univ.image fun x : Fin k → Fin (L+1) =>
    Finsupp.equivFunOnFinite.symm (fun i => (x i).val)

private theorem support_box {L : ℕ} (p : Poly k) (hd : p.totalDegree ≤ L) :
    p.support ⊆ box k L := by
  intro a ha
  have hs := (le_totalDegree ha).trans hd
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hs
  have h i := (Finset.single_le_sum (fun i _ => Nat.zero_le (a i)) (Finset.mem_univ i)).trans hs
  exact Finset.mem_image.mpr ⟨fun i => ⟨a i, Nat.lt_succ_of_le (h i)⟩,Finset.mem_univ _,by ext i; rfl⟩

private theorem slot_box {R : Type*} [CommRing R] (ν : R → ℝ) (hz : ν 0 = 0) {L : ℕ}
    (p : MvPolynomial (Fin k) R) (hs : p.support ⊆ box k L) :
    slotSq ν p = ∑ a ∈ box k L, factorialWeight a * ν (p.coeff a) := by
  exact Finset.sum_subset hs (fun a _ ha => by simp [not_mem_support_iff.mp ha,hz])

private theorem fock_box {L : ℕ} (p : Poly k) (hd : p.totalDegree ≤ L) :
    fockSq p = ∑ a ∈ box k L, factorialWeight a * Complex.normSq (p.coeff a) :=
  slot_box Complex.normSq (by simp) _ (support_box p hd)

private theorem combination_degree (P : Differential k) (v : Fin P.source → ℂ) (i : Fin P.target) :
    (combination P v i).totalDegree ≤ P.degree :=
  totalDegree_finsetSum_le (fun j _ => (totalDegree_smul_le _ _).trans (P.bounded i j))

/-- Resolve a fixed finite coefficient space into weighted scalar coordinates.
The maps may depend on the chosen center. -/
structure Resolution (s : ℕ) where
  index : Type
  [finite : Fintype index]
  weight : index → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  coord : index → (Fin s → ℂ) →ₗ[ℂ] ℂ

attribute [instance] Resolution.finite

def Resolution.sq (D : Resolution s) (v : Fin s → ℂ) : ℝ :=
  ∑ i, D.weight i * Complex.normSq (D.coord i v)

private def translatedCoeff (a : Fin k → ℂ) (α : Fin k →₀ ℕ) :
    (Fin s → Poly k) →ₗ[ℂ] (Fin s → ℂ) :=
  LinearMap.pi fun i => (lcoeff ℂ α).comp
    ((JetTransport.translate a).toLinearMap.comp (LinearMap.proj i))

private def resolveNext (P : Differential k) (D : Resolution P.target) (a : Fin k → ℂ) :
    Resolution P.source where
  index := ↥(box k P.degree) × D.index
  weight t := factorialWeight t.1.val * D.weight t.2
  nonneg t := mul_nonneg (factorialWeight_nonneg _) (D.nonneg t.2)
  coord t := (D.coord t.2).comp ((translatedCoeff a t.1.val).comp (combination P))

private theorem adjoin_box {R : Type*} [CommRing R] [Algebra ℂ R]
    (T : (Fin s → ℂ) →ₗ[ℂ] R) (a : Fin k → ℂ) {L : ℕ} (p : Fin s → Poly k)
    (hd : ∀ i, (p i).totalDegree ≤ L) : (adjoin T a p).support ⊆ box k L := by
  intro α h
  by_contra ho
  have hv : (fun i => (JetEmbedding.translate a (p i)).coeff α) = 0 := by
    funext i
    exact not_mem_support_iff.mp (fun ha => ho (support_box _ ((translate_degree a _).trans (hd i)) ha))
  exact mem_support_iff.mp h (by rw [JetEmbedding.adjoin_coeff,hv,map_zero])

private def arraySq {L : ℕ} (c : (Fin s → ℂ) → ℝ) (a : Fin k → ℂ) (p : Fin s → Poly k) : ℝ :=
  ∑ α ∈ box k L, factorialWeight α * c (translatedCoeff a α p)

private theorem adjoin_array {R : Type*} [CommRing R] [Algebra ℂ R]
    (T : (Fin s → ℂ) →ₗ[ℂ] R) (ν : R → ℝ) (hz : ν 0 = 0)
    (a : Fin k → ℂ) {L : ℕ} (p : Fin s → Poly k) (hd : ∀ i, (p i).totalDegree ≤ L) :
    slotSq ν (adjoin T a p) = arraySq (L := L) (ν ∘ T) a p := by
  rw [slot_box ν hz _ (adjoin_box T a p hd)]
  simp only [arraySq, JetEmbedding.adjoin_coeff]
  rfl

private theorem extend_resolved (P : Differential k) (F : Realization P.target)
    (hP : Function.Injective (combination P)) (a : Fin k → ℂ) (ν : F.carrier → ℝ)
    (hz : ν 0 = 0) (D : Resolution P.target) (hD : ∀ w, ν (F.T w) = D.sq w)
    (v : Fin P.source → ℂ) :
    slotSq ν ((extend P F hP a).T v) = (resolveNext P D a).sq v := by
  change slotSq ν (adjoin _ _ _) = _
  rw [adjoin_array _ _ hz _ _ (combination_degree P v)]
  simp only [arraySq, Function.comp_apply, hD, Resolution.sq, resolveNext,
    Fintype.sum_prod_type, Finset.mul_sum, mul_assoc, Finset.sum_coe_sort]
  exact (Finset.sum_coe_sort _ _).symm

private def component (f : (Fin s → ℂ) →ₗ[ℂ] ℂ) (p : Fin s → Poly k) : Poly k :=
  ∑ i, f (Pi.single i 1) • p i

private theorem component_degree (f : (Fin s → ℂ) →ₗ[ℂ] ℂ) (p : Fin s → Poly k)
    {L : ℕ} (hd : ∀ i, (p i).totalDegree ≤ L) : (component f p).totalDegree ≤ L :=
  totalDegree_finsetSum_le (fun j _ => (totalDegree_smul_le _ _).trans (hd j))

private theorem functional_entries (f : (Fin s → ℂ) →ₗ[ℂ] ℂ) (x : Fin s → ℂ) :
    ∑ i, x i • f (Pi.single i 1) = f x := by
  simp only [← map_smul,← map_sum]
  congr 1
  have he (i : Fin s) : x i • (Pi.single i (1:ℂ) : Fin s → ℂ) = Pi.single i (x i) := by
    funext j
    by_cases h : j=i <;> simp [Pi.single_apply,h]
  simpa only [he] using Finset.univ_sum_single x

private theorem component_coeff (f : (Fin s → ℂ) →ₗ[ℂ] ℂ) (a : Fin k → ℂ)
    (α : Fin k →₀ ℕ) (p : Fin s → Poly k) :
    (JetTransport.translate a (component f p)).coeff α = f (translatedCoeff a α p) := by
  rw [← functional_entries f]
  simp only [component,map_sum,map_smul,coeff_sum,coeff_smul,smul_eq_mul]
  exact Finset.sum_congr rfl (fun i _ => mul_comm ..)

private theorem outer_squares (D : Resolution s) (a : Fin k → ℂ) {L : ℕ} (p : Fin s → Poly k)
    (hd : ∀ i, (p i).totalDegree ≤ L) :
    arraySq (L := L) D.sq a p =
      ∑ t, D.weight t * fockSq (JetTransport.translate a (component (D.coord t) p)) := by
  have he (t : D.index) := fock_box _ ((translate_degree a _).trans (component_degree (D.coord t) p hd))
  simp only [arraySq,Resolution.sq, he, Finset.mul_sum, component_coeff]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  exact Finset.sum_congr rfl (fun α _ => by ring)

private theorem transport_nonneg (k L : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ transportConstant k L * (1+u)^L := by unfold transportConstant; positivity

private theorem outer_compare (D : Resolution s) (a b : Fin k → ℂ) {u : ℝ} (hu : 0 ≤ u)
    (hab : ∀ i, ‖a i-b i‖ ≤ u) {L : ℕ} (p : Fin s → Poly k) (hd : ∀ i, (p i).totalDegree ≤ L) :
    arraySq (L := L) D.sq a p ≤ (transportConstant k L * (1+u)^L)^2 * arraySq (L := L) D.sq b p := by
  rw [outer_squares _ _ _ hd,outer_squares _ _ _ hd,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  let v := component (D.coord t) p
  have he := center_change hu a b hab v (component_degree _ _ hd)
  have he2 := (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (transport_nonneg _ _ hu) (Real.sqrt_nonneg _))).mpr he
  simp only [jetNorm,mul_pow,Real.sq_sqrt (fockSq_nonneg _)] at he2
  rw [mul_left_comm,mul_pow]
  exact mul_le_mul_of_nonneg_left he2 (D.nonneg t)

private theorem extend_compare (P : Differential k) (F G : Realization P.target)
    (hP : Function.Injective (combination P)) (a b : Fin k → ℂ) {u : ℝ} (hu : 0 ≤ u)
    (hab : ∀ i, ‖a i-b i‖ ≤ u) (ν : F.carrier → ℝ) (μ : G.carrier → ℝ)
    (hν : ν 0 = 0) (hμ : μ 0 = 0) (D : Resolution P.target) (hD : ∀ w, μ (G.T w) = D.sq w)
    {K : ℝ} (hK : ∀ w, ν (F.T w) ≤ K^2 * μ (G.T w)) (v : Fin P.source → ℂ) :
    slotSq ν ((extend P F hP a).T v) ≤
      (K * (transportConstant k P.degree * (1+u)^P.degree))^2 * slotSq μ ((extend P G hP b).T v) := by
  let p := combination P v
  have hd := combination_degree P v
  have rep : μ ∘ G.T = D.sq := funext hD
  change slotSq ν (adjoin _ _ p) ≤ _ * slotSq μ (adjoin _ _ p)
  rw [adjoin_array _ _ hν _ _ hd,adjoin_array _ _ hμ _ _ hd,rep,mul_pow,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (outer_compare D a b hu hab p hd) (sq_nonneg K))
  unfold arraySq
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro α _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((hK _).trans_eq (by rw [hD])) (factorialWeight_nonneg _)

private def scalarResolution : Resolution 1 where
  index := Unit
  weight _ := 1
  nonneg _ := zero_le_one
  coord _ := LinearMap.proj 0

private theorem scalar_resolved (w : Fin 1 → ℂ) :
    Complex.normSq (JetEmbedding.scalar.T w) = scalarResolution.sq w := by
  simp [Resolution.sq,scalarResolution,JetEmbedding.scalar]

/-- The recursive squared factorial norm of the actual nested polynomial. -/
def cost (I : Ideal (Poly k)) (L : ℕ) (a : Fin k → ℂ) :
    (n : ℕ) → (frozen I L a n).carrier → ℝ
  | 0 => slotSq Complex.normSq
  | n+1 => slotSq (cost I L a n)

/-- Squared moving norm on the very coordinate space of the fixed sequence. -/
def movingSq (I : Ideal (Poly k)) (L : ℕ) (a : Fin k → ℂ) (n : ℕ)
    (v : Fin (sequence I L n).source → ℂ) : ℝ := cost I L a n ((frozen I L a n).T v)

private theorem cost_zero (I : Ideal (Poly k)) (L : ℕ) (a : Fin k → ℂ) (n : ℕ) :
    cost I L a n 0 = 0 := by
  cases n <;> exact slotSq_zero _

theorem cost_nonneg (I : Ideal (Poly k)) (L : ℕ) (a : Fin k → ℂ) (n : ℕ) :
    ∀ x, 0 ≤ cost I L a n x := by
  induction n with
  | zero => exact slotSq_nonneg _ Complex.normSq_nonneg
  | succ n ih => exact slotSq_nonneg _ ih

def coordinates (I : Ideal (Poly k)) (L : ℕ) (a : Fin k → ℂ) :
    (n : ℕ) → Resolution (sequence I L n).source
  | 0 => resolveNext (first I L) scalarResolution a
  | n+1 => resolveNext (sequence I L (n+1)) (coordinates I L a n) a

theorem coordinates_exact (I : Ideal (Poly k)) (L : ℕ) (a : Fin k → ℂ) (n : ℕ) :
    ∀ v, movingSq I L a n v = (coordinates I L a n).sq v := by
  induction n with
  | zero => exact extend_resolved (first I L) JetEmbedding.scalar _ a Complex.normSq (by simp) _ scalar_resolved
  | succ n ih =>
    exact extend_resolved (sequence I L (n+1)) (frozen I L a n) _ a
      (cost I L a n) (cost_zero I L a n) _ ih

private theorem slot_definite {R : Type*} [CommRing R] (ν : R → ℝ)
    (hν : ∀ x, 0 ≤ ν x) (hdef : ∀ x, ν x = 0 ↔ x = 0) (p : MvPolynomial (Fin k) R) :
    slotSq ν p = 0 ↔ p = 0 := by
  classical
  constructor
  · intro hp
    apply MvPolynomial.ext
    intro α
    by_cases hm : α ∈ p.support
    · have h := Finset.single_le_sum (s := p.support) (f := fun t => factorialWeight t * ν (p.coeff t))
        (fun t _ => mul_nonneg (factorialWeight_nonneg _) (hν _)) hm
      change factorialWeight α * ν (p.coeff α) ≤ slotSq ν p at h
      rw [hp] at h
      have hpos : 0 < factorialWeight α := Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hz := (hdef _).mp (le_antisymm (le_of_not_gt (fun hh => (not_le_of_gt (mul_pos hpos hh)) h)) (hν _))
      simpa using hz
    · simpa using not_mem_support_iff.mp hm
  · rintro rfl
    exact slotSq_zero _

theorem cost_eq_zero_iff (I : Ideal (Poly k)) (L : ℕ) (a : Fin k → ℂ) (n : ℕ) :
    ∀ x, cost I L a n x = 0 ↔ x = 0 := by
  induction n with
  | zero => exact slot_definite _ Complex.normSq_nonneg (fun _ => Complex.normSq_eq_zero)
  | succ n ih => exact slot_definite _ (cost_nonneg I L a n) ih

theorem movingSq_eq_zero_iff (I : Ideal (Poly k)) (L : ℕ) (a : Fin k → ℂ) (n : ℕ)
    (v : Fin (sequence I L n).source → ℂ) : movingSq I L a n v = 0 ↔ v = 0 := by
  change cost I L a n _ = 0 ↔ _
  rw [cost_eq_zero_iff, ← (frozen I L a n).T.map_zero, (frozen I L a n).injective.eq_iff]

/-- Scalar coefficient functionals give a concrete Euclidean realization of the norm. -/
def Resolution.euclidean (D : Resolution s) :
    (Fin s → ℂ) →ₗ[ℂ] EuclideanSpace ℂ D.index :=
  (WithLp.linearEquiv 2 ℂ (D.index → ℂ)).symm.toLinearMap.comp (LinearMap.pi
    fun i => (Real.sqrt (D.weight i) : ℂ) • D.coord i)

theorem Resolution.euclidean_sq (D : Resolution s) (v : Fin s → ℂ) :
    ‖D.euclidean v‖^2 = D.sq v := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro t _
  change ‖((Real.sqrt (D.weight t) : ℂ) * D.coord t v)‖^2 = _
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (D.nonneg _),Complex.normSq_eq_norm_sq]

theorem movingSq_euclidean (I : Ideal (Poly k)) (L : ℕ) (a : Fin k → ℂ) (n : ℕ)
    (v : Fin (sequence I L n).source → ℂ) :
    movingSq I L a n v = ‖(coordinates I L a n).euclidean v‖^2 :=
  (coordinates_exact I L a n v).trans ((coordinates I L a n).euclidean_sq v).symm

/-- The exponent sums the degree cutoffs once for each independent slot. -/
def growthDegree (I : Ideal (Poly k)) (L : ℕ) : ℕ → ℕ
  | 0 => L
  | n+1 => growthDegree I L n + (sequence I L (n+1)).degree

/-- Center-independent constant, a product of the scalar factors for the slots. -/
def growthConstant (I : Ideal (Poly k)) (L : ℕ) : ℕ → ℝ
  | 0 => transportConstant k L
  | n+1 => growthConstant I L n * transportConstant k (sequence I L (n+1)).degree

theorem growthConstant_nonneg (I : Ideal (Poly k)) (L n : ℕ) : 0 ≤ growthConstant I L n := by
  induction n with
  | zero => change 0 ≤ transportConstant k L; unfold transportConstant; positivity
  | succ n ih => exact mul_nonneg ih (by unfold transportConstant; positivity)

/-- Compare actual frozen embeddings at two centers. Both the coefficient
and the power are chosen before either center or the coordinate vector. -/
theorem compare_sq (I : Ideal (Poly k)) (L : ℕ) (a b : Fin k → ℂ)
    {u : ℝ} (hu : 0 ≤ u) (hab : ∀ i, ‖a i-b i‖ ≤ u) (n : ℕ) :
    ∀ v, movingSq I L a n v ≤ (growthConstant I L n * (1+u)^(growthDegree I L n))^2 *
      movingSq I L b n v := by
  induction n with
  | zero =>
    intro v
    have h := extend_compare (first I L) JetEmbedding.scalar JetEmbedding.scalar
      (combination_first_injective I L) a b hu hab Complex.normSq Complex.normSq (by simp) (by simp)
      _ scalar_resolved (K := 1) (fun w => by simp) v
    simpa only [one_mul] using h
  | succ n ih =>
    intro v
    have h := extend_compare (sequence I L (n+1)) (frozen I L a n) (frozen I L b n)
      (combination_next_injective _ _) a b hu hab (cost I L a n) (cost I L b n)
      (cost_zero ..) (cost_zero ..) _ (coordinates_exact I L b n) ih v
    have he : (growthConstant I L n * (1+u)^growthDegree I L n) *
        (transportConstant k (sequence I L (n+1)).degree * (1+u)^(sequence I L (n+1)).degree) =
        growthConstant I L (n+1) * (1+u)^growthDegree I L (n+1) := by
      rw [growthDegree,growthConstant,pow_add]
      ring
    rw [he] at h
    exact h

theorem compare_norm (I : Ideal (Poly k)) (L n : ℕ) (a b : EuclideanSpace ℂ (Fin k))
    (v : Fin (sequence I L n).source → ℂ) :
    let K := growthConstant I L n * (1+‖a-b‖)^growthDegree I L n
    let x := Real.sqrt (movingSq I L (fun i => a i) n v)
    let y := Real.sqrt (movingSq I L (fun i => b i) n v)
    x ≤ K*y ∧ y ≤ K*x := by
  have h (c e : EuclideanSpace ℂ (Fin k)) :=
    compare_sq I L (fun i => c i) (fun i => e i) (norm_nonneg (c-e))
      (fun i => PiLp.norm_apply_le (c-e) i) n v
  have hnorm (c e : EuclideanSpace ℂ (Fin k)) := Real.sqrt_le_sqrt (h c e)
  have hn (c e : EuclideanSpace ℂ (Fin k)) :
      0 ≤ growthConstant I L n * (1+‖c-e‖)^growthDegree I L n :=
    mul_nonneg (growthConstant_nonneg ..) (by positivity)
  simp only [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hn _ _)] at hnorm
  exact ⟨hnorm a b,by simpa only [norm_sub_rev b a] using hnorm b a⟩

/-- The evaluated differential is the last-slot vacuum; contraction has factor one. -/
theorem differential_contractive (I : Ideal (Poly k)) (L n : ℕ) (a : Fin k → ℂ)
    (v : Fin (sequence I L (n+1)).source → ℂ) :
    movingSq I L a n (((sequence I L (n+1)).matrix.map (eval a)).mulVec v) ≤
      movingSq I L a (n+1) v := by
  let P := sequence I L (n+1)
  let G := frozen I L a n
  have he := JetEmbedding.extension_at_zero P G (combination_next_injective _ _) a v
  let q := (extend P G (combination_next_injective _ _) a).T v
  have h := zero_slot_le (cost I L a n) (cost_nonneg I L a n) (cost_zero I L a n) q
  rw [eval_zero] at h
  exact (congrArg (cost I L a n) he.symm).le.trans h

theorem first_contractive (I : Ideal (Poly k)) (L : ℕ) (a : Fin k → ℂ)
    (v : Fin (sequence I L 0).source → ℂ) :
    Complex.normSq ((((sequence I L 0).matrix.map (eval a)).mulVec v) 0) ≤
      movingSq I L a 0 v := by
  have he := JetEmbedding.extension_at_zero (first I L) JetEmbedding.scalar
    (combination_first_injective I L) a v
  let q := (frozen I L a 0).T v
  have h := zero_slot_le Complex.normSq Complex.normSq_nonneg (by simp) q
  rw [eval_zero] at h
  exact (congrArg Complex.normSq he.symm).le.trans h

/-- All center dependence in the moving norm occurs inside translated
polynomial coefficients. The finite summation set is independent of the center. -/
def jetBox (k L : ℕ) := box k L

def levelCoefficient (P : Differential k) (a : Fin k → ℂ) (α : Fin k →₀ ℕ)
    (v : Fin P.source → ℂ) : Fin P.target → ℂ :=
  translatedCoeff a α (combination P v)

theorem first_sum (I : Ideal (Poly k)) (L : ℕ) (a : Fin k → ℂ)
    (v : Fin (first I L).source → ℂ) :
    movingSq I L a 0 v = ∑ α ∈ jetBox k L, factorialWeight α *
      Complex.normSq (levelCoefficient (first I L) a α v 0) :=
  adjoin_array JetEmbedding.scalar.T Complex.normSq (by simp) a _ (combination_degree _ v)

theorem next_sum (I : Ideal (Poly k)) (L n : ℕ) (a : Fin k → ℂ)
    (v : Fin (sequence I L (n+1)).source → ℂ) :
    movingSq I L a (n+1) v =
      ∑ α ∈ jetBox k (sequence I L (n+1)).degree, factorialWeight α *
        movingSq I L a n (levelCoefficient (sequence I L (n+1)) a α v) :=
  adjoin_array (frozen I L a n).T (cost I L a n) (cost_zero I L a n) a _ (combination_degree _ v)

end AD470.FrozenTransport
