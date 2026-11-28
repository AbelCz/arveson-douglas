import AD470.FormRows
import AD470.WeakClosure

/-! Graph closedness for the full exterior differential in physical
coordinates, with local tests on the normalized product measure. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace AD470.FormClosure
open WeakDolbeault ExteriorHomotopy FormRows
variable {k s : ℕ}

theorem row_selection (X : Type*) [AddCommGroup X] (k : ℕ) (t : Fin k → Bool) (j : Fin k) :
    (∀ u : Form X k, row k t u j = 0) ∨ ∃ b,
      (∀ u : Form X k, row k t u j = u b) ∨ (∀ u : Form X k, row k t u j = -(u b)) := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    refine Fin.cases ?_ (fun l => ?_) j
    · cases h : t 0
      · exact Or.inl (fun u => by simp [row,h])
      · exact Or.inr ⟨Fin.cons false (Fin.tail t), Or.inl (fun u => by simp [row,h,part])⟩
    · cases h : t 0
      · rcases ih (Fin.tail t) l with hz | ⟨b,hp | hn⟩
        · exact Or.inl (fun u => by simp [row,h,hz])
        · exact Or.inr ⟨Fin.cons false b, Or.inl (fun u => by simp [row,h,hp,part])⟩
        · exact Or.inr ⟨Fin.cons false b, Or.inr (fun u => by simp [row,h,hn,part])⟩
      · rcases ih (Fin.tail t) l with hz | ⟨b,hp | hn⟩
        · exact Or.inl (fun u => by simp [row,h,hz])
        · exact Or.inr ⟨Fin.cons true b, Or.inr (fun u => by simp [row,h,hp,part])⟩
        · exact Or.inr ⟨Fin.cons true b, Or.inl (fun u => by simp [row,h,hn,part])⟩

abbrev Fields (k s : ℕ) := Form (Space k → Fin s → ℂ) k
def Local (u : Fields k s) := ∀ t i, LocallyIntegrable (fun x => u t x i) (ProductKernel.flat k)
def Converges (u : ℕ → Fields k s) (v : Fields k s) := ∀ t i (K : Set (Space k)), IsCompact K →
  Tendsto (fun m => ∫ x in K, ‖u m t x i - v t x i‖ ∂ProductKernel.flat k) atTop (𝓝 0)

theorem row_local {u : Fields k s} (hu : Local u) (t j i) :
    LocallyIntegrable (fun x => row k t u j x i) (ProductKernel.flat k) := by
  rcases row_selection (Space k → Fin s → ℂ) k t j with hz | ⟨b,hp | hn⟩
  · simp only [hz,Pi.zero_apply]
    exact locallyIntegrable_zero
  · simpa only [hp] using hu b i
  · simpa only [hn,Pi.neg_apply] using (hu b i).neg

theorem row_converges {u : ℕ → Fields k s} {v : Fields k s} (h : Converges u v) (t j i)
    (K : Set (Space k)) (hK : IsCompact K) :
    Tendsto (fun m => ∫ x in K, ‖row k t (u m) j x i - row k t v j x i‖ ∂ProductKernel.flat k)
      atTop (𝓝 0) := by
  rcases row_selection (Space k → Fin s → ℂ) k t j with hz | ⟨b,hp | hn⟩
  · simp [hz]
  · simpa only [hp] using h b i K hK
  · simpa only [hn,Pi.neg_apply,neg_sub_neg,norm_sub_rev (v b _ i)] using h b i K hK

theorem weakD_closed {u v : ℕ → Fields k s} {a b : Fields k s}
    (hu : ∀ m, Local (u m)) (hv : ∀ m, Local (v m)) (ha : Local a) (hb : Local b)
    (hw : ∀ m, WeakD (u m) (v m)) (hua : Converges u a) (hvb : Converges v b) :
    WeakD a b := by
  intro t i
  exact WeakClosure.weakRow_closed _ _ _ _ (fun m j => row_local (hu m) t j i)
    (fun m => hv m t i) (row_local ha t · i) (hb t i) (fun m => hw m t i)
    (fun j => row_converges hua t j i) (hvb t i)

end AD470.FormClosure
