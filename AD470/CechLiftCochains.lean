import AD470.CechLiftFaces

/-! The center-independent recursive local cochains. The construction is
indexed by ordered tuples. Its restriction to increasing tuples uses the
least-index center throughout. -/
noncomputable section
open Metric
namespace AD470.CechLift
open FixedComplex GaussianTwist

variable {d : ℕ} {I : Ideal (Poly d)} {ι : Type*}
def Clique (a : ι → E d) (η : ℝ) {n : ℕ} (t : Tuple ι n) : Prop :=
  ∀ i j, dist (a (t i)) (a (t j)) ≤ 2*η

theorem clique_within {a : ι → E d} {η : ℝ} {m n : ℕ} {w : Tuple ι m} {t : Tuple ι n}
    (h : Clique a η t) (hw : Within w t) : Clique a η w := by
  intro i j
  obtain ⟨i',hi⟩ := hw i
  obtain ⟨j',hj⟩ := hw j
  simpa only [hi,hj] using h i' j'

def peak (W : ι → ℝ) {n : ℕ} (t : Tuple ι (n+1)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => W (t i))

theorem peak_ge (W : ι → ℝ) {n : ℕ} (t : Tuple ι (n+1)) (i) : W (t i) ≤ peak W t :=
  Finset.le_sup' (fun i => W (t i)) (Finset.mem_univ i)

theorem peak_mono (W : ι → ℝ) {m n : ℕ} {w : Tuple ι (m+1)} {t : Tuple ι (n+1)}
    (hw : Within w t) : peak W w ≤ peak W t := by
  apply Finset.sup'_le
  intro i _
  obtain ⟨j,hj⟩ := hw i
  rw [hj]
  exact peak_ge W t j

def allowance (T : Tower I) : ℕ → ℝ
  | 0 => T.cost 0
  | n+1 => T.cost (n+1) * ((n+2 : ℕ) * allowance T n)

theorem allowance_nonneg (T : Tower I) (n : ℕ) : 0 ≤ allowance T n := by
  induction n with
  | zero => exact T.cost_nonneg _
  | succ n ih => exact mul_nonneg (T.cost_nonneg _) (mul_nonneg (by positivity) ih)

private theorem ball_into_face {a : ι → E d} {η R : ℝ} {n l : ℕ}
    (hη : 10*η < R) (hR : 0 < R) {t : Tuple ι (n+1)} {w : Tuple ι (l+1)}
    (hc : Clique a η t) (hw : Within w t) :
    ball (a (t 0)) (R/2) ⊆ ball (a (w 0)) (2*R) := by
  obtain ⟨j,hj⟩ := hw 0
  intro z hz
  rw [mem_ball,hj]
  have h := dist_triangle z (a (t 0)) (a (t j))
  linarith [mem_ball.mp hz,hc 0 j]

abbrev Cochain (I : Ideal (Poly d)) (L n : ℕ) (ι : Type*) := Tuple ι (n+1) → E d → V I L n

structure Level (T : Tower I) (a : ι → E d) (η : ℝ) (W : ι → ℝ) (n : ℕ) where
  cochain : Cochain I T.L n ι
  holo : ∀ t, Clique a η t → DifferentiableOn ℂ (cochain t) (ball (a (t 0)) (2*(T.radius n).val))
  est : ∀ t, Clique a η t → ∀ z ∈ ball (a (t 0)) (2*(T.radius n).val),
    size I T.L n z (cochain t z) ≤ allowance T n * peak W t
  closed : ∀ t : Tuple ι (n+2), Clique a η t → ∀ z ∈ ball (a (t 0)) ((T.radius n).val/2),
    image I T.L n z (delta (n+1) cochain t z) = 0

def SeedEq (T : Tower I) (a : ι → E d) (η : ℝ) (p : Poly d) (c : Cochain I T.L 0 ι) : Prop :=
  ∀ t, Clique a η t → ∀ z ∈ ball (a (t 0)) (2*(T.radius 0).val), image I T.L 0 z (c t z) 0 = evalP p z

def FaceEq (T : Tower I) (a : ι → E d) (η : ℝ) {n : ℕ}
    (c : Cochain I T.L n ι) (v : Cochain I T.L (n+1) ι) : Prop :=
  ∀ t, Clique a η t → ∀ z ∈ ball (a (t 0)) (2*(T.radius (n+1)).val),
    image I T.L (n+1) z (v t z) = delta (n+1) c t z

theorem initial (T : Tower I) (a : ι → E d) {η : ℝ} (hη : 10*η < (T.radius 0).val)
    (p : Poly d) (hp : p ∈ I) (W : ι → ℝ) (hW : ∀ i z, z ∈ ball (a i) 1 → ‖evalP p z‖*half z ≤ W i) :
    ∃ e : Level T a η W 0, SeedEq T a η p e.cochain := by
  choose v hv he using fun i => T.seed p hp (a i) (W i) (hW i)
  let c : Cochain I T.L 0 ι := fun t => v (t 0)
  have rep : SeedEq T a η p c := fun t _ z hz => (he _ z hz).1
  refine ⟨⟨c,fun t _ => hv _,fun t _ z hz => (he _ z hz).2.trans
      (mul_le_mul_of_nonneg_left (peak_ge W t 0) (T.cost_nonneg _)),?_⟩,rep⟩
  intro t ht z hz
  have common (w : Tuple ι 1) (hw : Within w t) : image I T.L 0 z (c w z) = (fun _ => evalP p z) := by
    funext i
    rw [Subsingleton.elim i 0]
    exact rep w (clique_within ht hw) z (ball_into_face hη (T.radius 0).property.1 ht hw hz)
  rw [delta_value]
  change imageHom I T.L 0 z _ = _
  rw [← delta_map]
  change delta 1 (fun w => image I T.L 0 z (c w z)) t = 0
  rw [delta_congr _ (fun _ => fun _ => evalP p z) t common]
  simp [delta]

theorem successor (T : Tower I) (a : ι → E d) {η : ℝ} (W : ι → ℝ) {n : ℕ}
    (hprev : 10*η < (T.radius n).val) (hnew : 10*η < (T.radius (n+1)).val) (e : Level T a η W n) :
    ∃ e' : Level T a η W (n+1), FaceEq T a η e.cochain e'.cochain := by
  classical
  have hsolve (t : Tuple ι (n+2)) (ht : Clique a η t) :=
    T.step n (a (t 0)) (delta (n+1) e.cochain t) (((n+2:ℕ) : ℝ)*(allowance T n * peak W t))
      (delta_holomorphic _ _ _ (fun w hw => (e.holo w (clique_within ht hw)).mono
        (ball_into_face hprev (T.radius n).property.1 ht hw)))
      (e.closed t ht)
      (fun z hz => by
        rw [delta_value]
        exact delta_size (size I T.L n z) (size_sub I T.L n z) _ t _ (fun w hw =>
          (e.est w (clique_within ht hw) z (ball_into_face hprev (T.radius n).property.1 ht hw hz)).trans
            (mul_le_mul_of_nonneg_left (peak_mono W hw) (allowance_nonneg T n))))
  let c : Cochain I T.L (n+1) ι := fun t => if ht : Clique a η t then (hsolve t ht).choose else 0
  have hspec (t : Tuple ι (n+2)) (ht : Clique a η t) := (hsolve t ht).choose_spec
  have crep : FaceEq T a η e.cochain c := by
    intro t ht z hz
    simpa only [c,dif_pos ht] using ((hspec t ht).2 z hz).1
  refine ⟨⟨c,?_,?_,?_⟩,crep⟩
  · intro t ht
    simpa only [c,dif_pos ht] using (hspec t ht).1
  · intro t ht z hz
    simpa only [c,dif_pos ht,allowance,mul_assoc] using ((hspec t ht).2 z hz).2
  · intro t ht z hz
    rw [delta_value]
    change imageHom I T.L (n+1) z _ = _
    rw [← delta_map]
    have common (w : Tuple ι (n+2)) (hw : Within w t) :
        imageHom I T.L (n+1) z (c w z) = delta (n+1) (fun v => e.cochain v z) w :=
      (crep w (clique_within ht hw) z (ball_into_face hnew (T.radius (n+1)).property.1 ht hw hz)).trans
        (delta_value ..)
    exact (delta_congr _ _ t common).trans (delta_squared ..)

end AD470.CechLift
