import AD470.UniformKernel

noncomputable section
open scoped BigOperators Matrix
namespace AD470.GraphDivision
open LocalKernel PowerSeriesWiener WienerRing
open WienerMatrix (size size_nonneg)
open ChartSubstitution (coeffNorm)

variable {k s m : ℕ}

/-- Scale the graph so its full input has bounded size, however large the
given preimage is. The parameters of the kernel theorem are uniform in t. -/
def graph (A : Fin s → Poly k) (t : ℂ) : Matrix (Fin 1) (Fin (s+1)) (Poly k) :=
  fun _ => Fin.cons (α := fun _ : Fin (s+1) => Poly k) 1 (fun i => -(A i * MvPolynomial.C t⁻¹))

theorem graph_degree (A : Fin s → Poly k) (hA : ∀ i, (A i).totalDegree ≤ m) (t : ℂ) :
    ∀ i a, (graph A t i a).totalDegree ≤ m := by
  intro _ a
  refine Fin.cases ?_ (fun l => ?_) a
  · simp [graph]
  · simp only [graph,Fin.cons_succ,MvPolynomial.totalDegree_neg]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [hA])

theorem top_in_ideal (A : Fin s → Poly k) (t : ℂ) {n : ℕ}
    (P : Matrix (Fin (s+1)) (Fin n) (Poly k)) (hP : graph A t * P = 0) (a : Fin n) :
    P 0 a ∈ Ideal.span (Set.range A) := by
  have he := congrFun (congrFun hP 0) a
  change (∑ i, Fin.cons (α := fun _ : Fin (s+1) => Poly k) 1 (fun l => -(A l * MvPolynomial.C t⁻¹)) i * P i a) = 0 at he
  rw [Fin.sum_univ_succ] at he
  simp only [Fin.cons_zero,Fin.cons_succ,one_mul,neg_mul,Finset.sum_neg_distrib,
    ← sub_eq_add_neg,sub_eq_zero] at he
  rw [he]
  apply Ideal.sum_mem
  intro i _
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i,rfl⟩))

private theorem scaled_entry_norm (t : ℂ) (f : Taylor k) :
    size (t • f) = ‖t‖ * size f := by
  change (∑' a, ‖coeff (t • f) a‖) = _
  simp only [LocalKernel.coeff_smul,norm_mul,tsum_mul_left,WienerMatrix.size,WienerConvolution.normOne]

private theorem size_pos {F : Taylor k} (hf : F ≠ 0) : 0 < size F := by
  exact (norm_pos_iff.mpr (show (F : WienerNeumann.L1 _) ≠ 0 from hf)).trans_eq
    (WienerNeumann.norm_eq_normOne F)

private def graphInput (A : Fin s → Poly k) (t : ℂ) (ht : t ≠ 0) (F : Taylor k)
    (f : Fin s → Taylor k) (hf : ∑ i, ofPolynomial _ (A i) * f i = F) : Inputs (graph A t) := by
  let φ := ofPolynomial (Fin k)
  refine ⟨Fin.cons (α := fun _ : Fin (s+1) => Taylor k) F (fun i => t • f i),?_⟩
  funext i
  change (∑ a, φ (Fin.cons (α := fun _ : Fin (s+1) => Poly k) 1 (fun l => -(A l * MvPolynomial.C t⁻¹)) a) *
    Fin.cons (α := fun _ : Fin (s+1) => Taylor k) F (fun l => t • f l) a) = 0
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,map_one,one_mul,map_neg,map_mul,neg_mul,
    Finset.sum_neg_distrib,← sub_eq_add_neg,sub_eq_zero]
  rw [← hf]
  apply Finset.sum_congr rfl
  intro l _
  have ht1 : φ (MvPolynomial.C t⁻¹) * φ (MvPolynomial.C t) = 1 := by
    rw [← map_mul,← map_mul,inv_mul_cancel₀ ht,map_one,map_one]
  change φ (A l) * f l = (φ (A l)*φ (MvPolynomial.C t⁻¹)) * (φ (MvPolynomial.C t)*f l)
  rw [mul_assoc,← mul_assoc (φ (MvPolynomial.C t⁻¹)),ht1,one_mul]

/-- The initial scalar image step of the fixed polynomial complex on a
polydisk. The cutoff, list length, norm bound and shrink precede the
generating row and the input; there is no bound on the original preimage. -/
theorem uniform_image_lift (k m s : ℕ) :
    ∃ L N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ r : Radius,
      ∀ A : Fin s → Poly k, (∀ i, (A i).totalDegree ≤ m) →
      ∀ F : Taylor k, (∃ f : Fin s → Taylor k, ∑ i, ofPolynomial _ (A i)*f i = F) →
      ∃ n ≤ N, ∃ p : Fin n → Poly k,
        (∀ a, p a ∈ Ideal.span (Set.range A) ∧ (p a).totalDegree ≤ L ∧
          coeffNorm (fun _ => 1) (p a) ≤ C) ∧
        ∃ g : Fin n → Taylor k, vectorSize g ≤ C*size F ∧
          ∑ a, restrictHom k r (ofPolynomial _ (p a)) * g a = restriction r F := by
  obtain ⟨L,N,K,hK,r,hs⟩ := uniform_polynomial_kernel k m 1 (s+1)
  refine ⟨L,N,2*K,by positivity,r,?_⟩
  intro A hA F hf
  by_cases hz : F=0
  · subst F
    refine ⟨0,Nat.zero_le _,Fin.elim0,fun a => a.elim0,Fin.elim0,?_,?_⟩
    · simp [vectorSize,WienerMatrix.size,WienerConvolution.normOne]
    · simpa only [Finset.univ_eq_empty,Finset.sum_empty] using (map_zero (restrictHom k r)).symm
  obtain ⟨f,he⟩ := hf
  let M := vectorSize f
  have hm : 0 ≤ M := Finset.sum_nonneg fun i _ => size_nonneg _
  let t : ℝ := size F / (1+M)
  have ht : 0 < t := div_pos (size_pos hz) (by linarith)
  have htm : t*M ≤ size F := by
    calc
      _ ≤ t*(1+M) := mul_le_mul_of_nonneg_left (by linarith) ht.le
      _ = _ := div_mul_cancel₀ _ (by linarith)
  let H := graphInput A (t:ℂ) (by exact_mod_cast ht.ne') F f he
  have hnorm : vectorSize H.val ≤ 2*size F := by
    change (∑ a, size (Fin.cons (α := fun _ : Fin (s+1) => Taylor k) F (fun i => (t:ℂ) • f i) a)) ≤ _
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,scaled_entry_norm,← Finset.mul_sum,
      Complex.norm_real,Real.norm_of_nonneg ht.le]
    change size F + t*M ≤ _
    linarith
  obtain ⟨n,hn,P,hker,hdeg,hcol,T,hT⟩ := hs (graph A t) (graph_degree A hA _)
  obtain ⟨hc,hsum⟩ := hT H
  refine ⟨n,hn,P 0,fun a => ⟨top_in_ideal A _ P hker a,hdeg _ _,?_⟩,T H,?_,congrFun hsum 0⟩
  · exact (Finset.single_le_sum (s := Finset.univ) (f := fun i => coeffNorm (fun _ => 1) (P i a))
      (fun i _ => ChartSubstitution.coeffNorm_nonneg (fun _ => zero_le_one) _) (Finset.mem_univ 0)).trans
      ((hcol a).trans (by linarith))
  · exact hc.trans ((mul_le_mul_of_nonneg_left hnorm hK).trans_eq (by ring))

end AD470.GraphDivision
