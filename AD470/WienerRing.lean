import AD470.WienerPerturbation

noncomputable section
namespace AD470.WienerRing
open WienerConvolution WienerPerturbation WienerNeumann

/-- Use a type synonym for the concrete lp carrier with convolution multiplication. -/
def W (S : Type*) := L1 S

variable {S : Type*}
def coeff (a : W S) : S → ℂ := (show L1 S from a)

@[ext] theorem ext {a b : W S} (h : ∀ i, coeff a i = coeff b i) : a = b :=
  Subtype.ext (funext h)

theorem abs_coeff (a : W S) : AbsolutelySummable (coeff a) := absSummable (show L1 S from a)

instance : AddCommGroup (W S) := inferInstanceAs (AddCommGroup (L1 S))

def point (i : S) (c : ℂ) : W S := by
  classical
  exact pack (fun j => if j=i then c else 0) (by
    apply summable_of_finite_support
    apply (Set.finite_singleton i).subset
    intro x hx
    by_contra h
    have h' : x ≠ i := by simpa using h
    exact hx (by simp [h']))

@[simp] theorem coeff_point [DecidableEq S] (i j : S) (c : ℂ) :
    coeff (point i c) j = if j=i then c else 0 := by
  by_cases h : j=i <;> simp [point,coeff,pack,h]

@[simp] theorem coeff_zero (i : S) : coeff (0 : W S) i = 0 := rfl
@[simp] theorem coeff_add (a b : W S) (i : S) : coeff (a+b) i = coeff a i + coeff b i := rfl
@[simp] theorem coeff_neg (a : W S) (i : S) : coeff (-a) i = -coeff a i := rfl

variable [AddCommMonoid S]

instance : One (W S) := ⟨point 0 1⟩
instance : Mul (W S) := ⟨fun a b => leftMultiply (show L1 S from a) (show L1 S from b)⟩

theorem coeff_one : coeff (1 : W S) = delta := by
  classical
  funext i
  change coeff (point 0 1) i = _
  rw [coeff_point]
  by_cases h : i=0 <;> simp [delta,h]

theorem coeff_mul (a b : W S) : coeff (a*b) = convolution (coeff a) (coeff b) := rfl

instance : CommRing (W S) where
  __ := inferInstanceAs (AddCommGroup (W S))
  mul := (· * ·)
  one := 1
  mul_assoc a b c := by
    apply ext; intro i
    exact congrFun (convolution_assoc (abs_coeff a) (abs_coeff b) (abs_coeff c)) i
  mul_comm a b := by apply ext; intro i; exact congrFun (convolution_comm (coeff a) (coeff b)) i
  one_mul a := by apply ext; intro i; rw [coeff_mul, coeff_one, convolution_delta_left]
  mul_one a := by apply ext; intro i; rw [coeff_mul, coeff_one, convolution_delta_right]
  left_distrib a b c := by
    apply ext; intro i
    exact congrFun (convolution_add_right (abs_coeff a) (abs_coeff b) (abs_coeff c)) i
  right_distrib a b c := by
    apply ext; intro i
    exact congrFun (convolution_add_left (abs_coeff a) (abs_coeff b) (abs_coeff c)) i
  zero_mul a := by
    apply ext; intro i
    rw [coeff_mul]
    simp only [convolution,coeff_zero, zero_mul, mul_zero, tsum_zero]
  mul_zero a := by
    apply ext; intro i
    rw [coeff_mul]
    simp only [convolution,coeff_zero, zero_mul, mul_zero, tsum_zero]

theorem normOne_mul (a b : W S) : normOne (coeff (a*b)) ≤ normOne (coeff a) * normOne (coeff b) :=
  (convolution_summable_and_bound (abs_coeff a) (abs_coeff b)).2

theorem point_mul_point (i j : S) (a b : ℂ) :
    point i a * point j b = point (i+j) (a*b) := by
  classical
  apply ext; intro c
  rw [coeff_mul, convolution, coeff_point]
  by_cases h : c = i+j
  · subst c
    let t : Fiber (i+j) := ⟨(i,j),rfl⟩
    rw [tsum_eq_single t]
    · simp [t]
    · intro p hp
      have hpair : p.val.1 ≠ i ∨ p.val.2 ≠ j := by
        by_contra! ha
        exact hp (Subtype.ext (Prod.ext ha.1 ha.2))
      rcases hpair with h₁ | h₂ <;> simp [*]
  · rw [if_neg h]
    rw [← (show (∑' _ : Fiber c, (0:ℂ)) = 0 from tsum_zero)]
    apply tsum_congr
    intro p
    have he : p.val.1 + p.val.2 = c := p.property
    by_cases h₁ : p.val.1 = i
    · have h₂ : p.val.2 ≠ j := fun h₂ => h (by simpa [h₁,h₂] using he.symm)
      simp [h₂]
    · simp [h₁]

omit [AddCommMonoid S] in
theorem point_add (i : S) (a b : ℂ) : point i (a+b) = point i a + point i b := by
  classical
  apply ext; intro j
  by_cases h : j=i <;> simp [h]

def constantHom : ℂ →+* W S where
  toFun := point 0
  map_one' := rfl
  map_zero' := by classical apply ext; intro j; simp
  map_mul' a b := by rw [point_mul_point,zero_add]
  map_add' := point_add 0

end AD470.WienerRing
