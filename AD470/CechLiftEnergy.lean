import AD470.CechLiftSum
import AD470.GaussianOverlap

/-! A uniform Gaussian moving-energy estimate for the sums of lattice cochains. -/
noncomputable section
open Set Filter Metric MeasureTheory Function
open scoped ENNReal BigOperators
namespace AD470.CechLift
open FixedComplex GaussianTwist CechFormsWeights LatticeCover WeakDolbeault
variable {d : ℕ} {η : ℝ} {I : Ideal (Poly d)}

abbrev CliqueTuple (d : ℕ) (η : ℝ) (n : ℕ) :=
  {t : Tuple (Index d) (n+1) // Clique (LatticePartition.node η) η t}

def tupleCenter {n : ℕ} (t : CliqueTuple d η n) : GaussianTwist.E d :=
  LatticePartition.node η (t.val 0)

def tupleCount (d : ℕ) (η R : ℝ) (n : ℕ) : ℕ :=
  (bound d (mesh d η) (R+2*η))^(n+1)

theorem tuple_overlap (hη : 0 < η) (R : ℝ) (n : ℕ) :
    GaussianOverlap.Overlap (fun t : CliqueTuple d η n => ball (tupleCenter t) R)
      (tupleCount d η R n) := by
  classical
  intro s x hs
  let K := nearby d (mesh d η) (R+2*η) x
  let emb (t : s) (i : Fin (n+1)) : K := ⟨t.val.val i, by
    apply contains d (mesh_pos d hη)
    exact (dist_triangle x (tupleCenter t.val) _).trans
      (add_le_add (mem_ball.mp (hs _ t.property)).le (t.val.property 0 i))⟩
  have hj : Injective emb := by
    intro a b hab
    exact Subtype.ext (Subtype.ext (funext fun i => congrArg Subtype.val (congrFun hab i)))
  have hc := Fintype.card_le_of_injective emb hj
  simpa [tupleCount,K,Fintype.card_fun,card_nearby] using hc

private def patch {n : ℕ} (t : CliqueTuple d η n) : Set (Space d) :=
  physical ⁻¹' ball (tupleCenter t) η

private theorem patch_overlap (hη : 0 < η) (n : ℕ) :
    GaussianOverlap.Overlap (patch (d := d) (η := η) (n := n)) (tupleCount d η η n) :=
  fun s x hs => tuple_overlap hη η n s (physical x) hs

private theorem patch_zero {T : Tower I} {N n : ℕ} {p : Poly d} (G : LatticeFamily T η N p)
    (hη : 0 < η) (hn : n ≤ N) (t : CliqueTuple d η n) (b) (x : Space d) (hx : x ∉ patch t) :
    CechForms.factor hη n t.val b x • (G.stage n hn).cochain t.val (physical x) = 0 := by
  suffices hf : CechForms.factor hη n t.val b x = 0 by rw [hf,zero_smul]
  by_contra hf
  have hall := CechForms.factor_support hη n t.val b (subset_closure hf)
  exact hx (mem_ball.mpr (by change dist (physical x) (LatticePartition.node η (t.val 0)) < η; linarith [hall 0]))

private theorem clique_tsum {T : Tower I} {N n : ℕ} {p : Poly d} (G : LatticeFamily T η N p)
    (hη : 0 < η) (hn : n ≤ N) (hr : 10*η < (T.radius n).val) (b) :
    (fun x => ∑' t : CliqueTuple d η n, CechForms.factor hη n t.val b x •
      (G.stage n hn).cochain t.val (physical x)) = glued G hη n hn b := by
  classical
  funext x c
  let u (t : CliqueTuple d η n) := CechForms.factor hη n t.val b x • (G.stage n hn).cochain t.val (physical x)
  have hfin := GaussianOverlap.finite_active patch _ (patch_overlap hη n) x
  have hs : Summable u := summable_of_ne_finset_zero (s := hfin.toFinset)
    (fun t ht => patch_zero G hη hn t b x (fun hx => ht (hfin.mem_toFinset.mpr hx)))
  change (∑' t, u t) c = ∑' t, term G hη hn t b c x
  rw [tsum_apply hs]
  change (∑' t : CliqueTuple d η n, (fun z => term G hη hn z b c x) t.val) = _
  apply Subtype.val_injective.tsum_eq (f := fun z => term G hη hn z b c x)
  intro t ht
  have hf : CechForms.factor hη n t b x ≠ 0 := fun h => ht (by simp [term,h])
  exact ⟨⟨t,(factor_geometry hη hr t b x hf).1⟩,rfl⟩

private theorem patch_bound {T : Tower I} {N n : ℕ} {p : Poly d} (G : LatticeFamily T η N p)
    (hη : 0 < η) (hn : n ≤ N) (hr : 10*η < (T.radius n).val)
    (B : ℝ) (hB : 0 ≤ B) (t : CliqueTuple d η n) (b) (x : Space d)
    (hb : ‖CechForms.factor hη n t.val b x‖ ≤ B^n) (hx : x ∈ patch t) :
    (GraphCore.size I T.L n x (CechForms.factor hη n t.val b x •
      (G.stage n hn).cochain t.val (physical x)))^2 ≤
      (B^n * allowance T n)^2 * GaussianOverlap.input p (tupleCenter t) η := by
  have he := G.local_estimate n hn t.val t.property (physical x)
    (mem_ball.mpr (by have h := mem_ball.mp hx; change dist (physical x) (tupleCenter t) < η at h
                      change dist (physical x) (tupleCenter t) < _; linarith))
  let v := (G.stage n hn).cochain t.val (physical x)
  have hs : GraphCore.size I T.L n x v = size I T.L n (physical x) v := mul_comm _ _
  rw [GraphCore.size_smul]
  change (‖_‖ * GraphCore.size I T.L n x v)^2 ≤ _
  have hu := mul_le_mul hb (hs.le.trans he) (GraphCore.size_nonneg ..) (pow_nonneg hB n)
  have hh := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (GraphCore.size_nonneg ..)) hu 2
  simpa only [GaussianOverlap.input,evalP,mul_pow,mul_assoc] using hh

theorem glued_energy (T : Tower I) (hη : 0 < η) (n : ℕ) (hr : 10*η < (T.radius n).val) :
    ∃ M : ℝ, ∀ {N : ℕ} {p : Poly d} (G : LatticeFamily T η N p) (hn : n ≤ N),
      SolverEnergy.Finite I T.L n (glued G hη n hn) ∧
      MovingSolver.norm I T.L n (glued G hη n hn) ≤ M * Real.sqrt (fockSq p) := by
  classical
  obtain ⟨B,hB,hfactor⟩ := CechForms.factor_bound d hη
  obtain ⟨V,hV,hvol⟩ := GaussianOverlap.uniform_support_volume d η
  let K := tupleCount d η η n
  let J := tupleCount d η (2+2*η) n
  let C := (B^n * allowance T n)^2
  let A : ℝ := (K:ℝ)*C*V*(Real.exp 1*(d.factorial:ℝ)*(J:ℝ))
  let m := Fintype.card (Fin d → Bool)
  have hA : 0 ≤ A := by dsimp [A,C]; positivity
  refine ⟨Real.sqrt ((m:ℝ)*A),?_⟩
  intro N p G hn
  let f := glued G hη n hn
  have he (b : Fin d → Bool) : (∫⁻ x, ENNReal.ofReal (GraphCore.sq I T.L n (f b) x) ∂ProductKernel.flat d)
      ≤ ENNReal.ofReal (A*fockSq p) := by
    have h := GaussianOverlap.moving_patch_energy I T.L n tupleCenter η hη.le J
      (tuple_overlap hη _ n) p patch (fun t => (isOpen_ball.preimage (chart d).continuous).measurableSet)
      K (patch_overlap hη n) V C hV (sq_nonneg _) (fun t => hvol (tupleCenter t) (patch t)
        (fun x hx => ⟨physical x,hx,rfl⟩))
      (fun t x => CechForms.factor hη n t.val b x • (G.stage n hn).cochain t.val (physical x))
      (fun t x hx => patch_zero G hη hn t b x hx)
      (fun t x hx => patch_bound G hη hn hr B hB t b x (hfactor n t.val b x) hx)
    rw [clique_tsum G hη hn hr b] at h
    convert h using 2 <;> dsimp [A] <;> ring
  have htot : MovingSolver.total I T.L n f ≤ ENNReal.ofReal ((m:ℝ)*A*fockSq p) := by
    rw [SolverEnergy.total_eq]
    calc
      _ ≤ ∑ _ : Fin d → Bool, ENNReal.ofReal (A*fockSq p) := Finset.sum_le_sum fun b _ => he b
      _ = _ := by
        rw [mul_assoc (m:ℝ) A (fockSq p),ENNReal.ofReal_mul (Nat.cast_nonneg m)]
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,ENNReal.ofReal_natCast,m]
  have hf : SolverEnergy.Finite I T.L n f := ⟨fun b => measurable_pi_lambda _ (fun c =>
    (glued_smooth G hη n hn hr b c).continuous.measurable), htot.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hf,?_⟩
  change (MovingSolver.total I T.L n f ^ (1/2 : ℝ)).toReal ≤ _
  rw [← ENNReal.toReal_rpow,← Real.sqrt_eq_rpow]
  rw [← Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) hA)]
  apply Real.sqrt_le_sqrt
  simpa [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hA) (fockSq_nonneg p))] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top htot

end AD470.CechLift
