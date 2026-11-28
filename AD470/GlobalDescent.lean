import AD470.DescentEnergy

/-! Descending through the specified finite complex with the concrete
moving Gaussian solution operator. -/
noncomputable section
open MeasureTheory
namespace AD470.GlobalDescent
open ExteriorHomotopy WeakDolbeault FormRows SolverEnergy WeakPolynomialMatrix DescentEnergy
open MovingSolver (productHomotopy)

private theorem weight_le {k : ℕ} (t : Fin k → Bool) : weight t ≤ k := by
  calc
    _ ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum (fun i _ => by cases t i <;> decide)
    _ = k := by simp

private theorem row_top {X : Type*} [AddCommGroup X] (k : ℕ) (u : Form X k) (h : Pure u k)
    (t : Fin k → Bool) (j : Fin k) : row k t u j = 0 := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    have h0 : part false u = 0 := by
      funext b
      apply h
      rw [weight_cons]; simp only [Bool.false_eq_true,↓reduceIte,zero_add]
      have := weight_le b
      omega
    have h1 : Pure (part true u) k := by
      intro b hb
      apply h
      rw [weight_cons]; simp only [if_true]; omega
    have hz (i) : row k (Fin.tail t) (0 : Form X k) i = 0 := by
      rcases row_cases k (Fin.tail t) (0 : Form X k) i with hz|⟨_,hz|hz⟩ <;> simpa using hz
    refine Fin.cases ?_ (fun i => ?_) j <;> cases ht : t 0 <;>
      simp [row,ht,h0,ih _ h1,hz]

theorem top_closed {d s : ℕ} (u : FormClosure.Fields d s) (h : Pure u d) : WeakD u 0 := by
  intro t i φ _ _
  simp [row_top d u h,Pi.zero_apply]

variable {d : ℕ} (I : Ideal (Poly d)) (L : ℕ)

/-- Cost with n as the starting coefficient slot and l as the remaining
number of corrections. Every factor is fixed before the polynomial input. -/
def cost (M : ℕ → ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => M n
  | l+1 => M n + (MovingHomotopyBound.bound I L (n+1) d).toReal * cost M (n+1) l

theorem cost_nonneg (M : ℕ → ℝ) (hM : ∀ n, 0 ≤ M n) (n l : ℕ) : 0 ≤ cost I L M n l := by
  induction l generalizing n with
  | zero => exact hM n
  | succ l ih => exact add_nonneg (hM n) (mul_nonneg ENNReal.toReal_nonneg (ih _))

private def Success (a : (n : ℕ) → MovingSolver.Fields I L n) (M : ℕ → ℝ) (A : ℝ) (n : ℕ) :=
  ∃ t : MovingSolver.Fields I L n, Finite I L n t ∧ Pure t n ∧ WeakD t 0 ∧
    act (P I L n) t = act (P I L n) (a n) ∧ MovingSolver.norm I L n t ≤ cost I L M n (d-n)*A

/-- A partition cochain with the full exact horizontal equations gives a
global closed degree-zero lift, with a constant independent of the input. -/
theorem descend (a : (n : ℕ) → MovingSolver.Fields I L n) (M : ℕ → ℝ) (A : ℝ)
    (hf : ∀ n, n ≤ d → Finite I L n (a n)) (hp : ∀ n, n ≤ d → Pure (a n) n)
    (hD : ∀ n, n < d → WeakD (a n) (down I L n (a (n+1))))
    (hM : ∀ n, n ≤ d → MovingSolver.norm I L n (a n) ≤ M n * A) :
    ∃ c : MovingSolver.Fields I L 0, Finite I L 0 c ∧ Pure c 0 ∧ WeakD c 0 ∧
      act (P I L 0) c = act (P I L 0) (a 0) ∧ MovingSolver.norm I L 0 c ≤ cost I L M 0 d * A := by
  have start : Success I L a M A d := by
    refine ⟨a d,hf d le_rfl,hp d le_rfl,top_closed _ (hp d le_rfl),rfl,?_⟩
    simpa only [Nat.sub_self,cost] using hM d le_rfl
  have step (n : ℕ) (hn : n < d) (hs : Success I L a M A (n+1)) : Success I L a M A n := by
    obtain ⟨t,ht,htp,htc,himage,hbound⟩ := hs
    let v := productHomotopy t
    obtain ⟨hvp,hvd,hvn⟩ := MovingSolver.productHomotopy_on_closed I hn t ht.1 ht.2 htp htc
    have hv : Finite I L (n+1) v := finite_homotopy I L (n+1) t ht 
    have hw := down_finite I L n v hv
    have hw' := down_finite I L n t ht
    have hDw := weakD_act (P I L (n+1)) (form_local I L (n+1) _ hv)
      (form_local I L (n+1) _ ht) hvd
    have hann : down I L n t = down I L n (a (n+1)) := himage
    have hDa := hD n hn
    rw [← hann] at hDa
    let c := a n - down I L n v
    have hclosed := weakD_sub (form_local I L n _ (hf n hn.le)) (form_local I L n _ hw)
      (form_local I L n _ hw') (form_local I L n _ hw') hDa hDw
    have hnext := pure_act (P I L (n+1)) hvp
    refine ⟨c,finite_sub I L n _ _ (hf n hn.le) hw,?_,by simpa only [sub_self] using hclosed,?_,?_⟩
    · intro b hb
      change a n b - act (P I L (n+1)) (productHomotopy t) b = 0
      rw [hp n hn.le b hb,hnext b hb,sub_zero]
    · funext b
      change fieldMap (P I L n) (a n b - _) = _
      rw [map_sub]
      have he := congrFun (chain I L n v) b
      change fieldMap (P I L n) (down I L n v b) = 0 at he
      rw [he,sub_zero]; rfl
    · rw [show d-n = (d-(n+1))+1 by omega,cost,add_mul,mul_assoc]
      exact (norm_sub I L n _ _ (hf n hn.le) hw).trans (add_le_add (hM n hn.le)
        ((down_norm I L n v hv).trans (hvn.trans (mul_le_mul_of_nonneg_left hbound ENNReal.toReal_nonneg))))
  have h0 := Nat.decreasingInduction (motive := fun n _ => Success I L a M A n)
    (fun n hn => step n hn) start (Nat.zero_le d)
  simpa only [Success,Nat.sub_zero] using h0

end AD470.GlobalDescent
