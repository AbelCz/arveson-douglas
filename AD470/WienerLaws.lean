import AD470.WienerConvolution

noncomputable section
namespace AD470.WienerConvolution

variable {S : Type*} [AddMonoid S]

private abbrev Triple (c : S) := {p : (S × S) × S // (p.1.1 + p.1.2) + p.2 = c}

private def groupLeft (c : S) : (Σ q : Fiber c, Fiber q.val.1) ≃ Triple c where
  toFun x := ⟨(x.2.val, x.1.val.2), by
    have h : x.2.val.1 + x.2.val.2 = x.1.val.1 := x.2.property
    rw [h]
    exact x.1.property⟩
  invFun x := ⟨⟨(x.val.1.1+x.val.1.2,x.val.2),x.property⟩,⟨x.val.1,rfl⟩⟩
  left_inv := by
    rintro ⟨⟨⟨a,z⟩,ha⟩,⟨⟨x,y⟩,h⟩⟩
    change x+y=a at h
    subst a
    rfl
  right_inv _ := rfl

private def groupRight (c : S) : (Σ q : Fiber c, Fiber q.val.2) ≃ Triple c where
  toFun x := ⟨((x.1.val.1,x.2.val.1),x.2.val.2), by
    have h : x.2.val.1 + x.2.val.2 = x.1.val.2 := x.2.property
    rw [add_assoc, h]
    exact x.1.property⟩
  invFun x := ⟨⟨(x.val.1.1,x.val.1.2+x.val.2),by
    change x.val.1.1 + (x.val.1.2 + x.val.2) = c
    rw [← add_assoc]; exact x.property⟩,⟨(x.val.1.2,x.val.2),rfl⟩⟩
  left_inv := by
    rintro ⟨⟨⟨x,a⟩,ha⟩,⟨⟨y,z⟩,h⟩⟩
    change y+z=a at h
    subst a
    rfl
  right_inv _ := rfl

/-- Reassociate the actual absolutely convergent convolution by regrouping
the triple series over its fixed-output fiber. -/
theorem convolution_assoc {f g h : S → ℂ} (hf : AbsolutelySummable f)
    (hg : AbsolutelySummable g) (hh : AbsolutelySummable h) :
    convolution (convolution f g) h = convolution f (convolution g h) := by
  funext c
  let term (u : Triple c) := f u.val.1.1 * g u.val.1.2 * h u.val.2
  have hs : Summable term :=
    (summable_mul_of_summable_norm (hf.mul_norm hg) hh).subtype _
  have hl := (groupLeft c).summable_iff.mpr hs
  have hr := (groupRight c).summable_iff.mpr hs
  calc
    convolution (convolution f g) h c =
        ∑' (q : Fiber c) (xy : Fiber q.val.1), term (groupLeft c ⟨q,xy⟩) := by
            unfold convolution
            apply tsum_congr
            intro q
            exact (tsum_mul_right).symm
    _ = ∑' u, term u := hl.tsum_sigma.symm.trans ((groupLeft c).tsum_eq term)
    _ = ∑' (q : Fiber c) (yz : Fiber q.val.2), term (groupRight c ⟨q,yz⟩) :=
            ((groupRight c).tsum_eq term).symm.trans hr.tsum_sigma
    _ = convolution f (convolution g h) c := by
            unfold convolution
            apply tsum_congr
            intro q
            simp only [groupRight, term, Equiv.coe_fn_mk, mul_assoc]
            exact tsum_mul_left

def delta (x : S) : ℂ := by classical exact if x=0 then 1 else 0

theorem convolution_delta_left (f : S → ℂ) : convolution delta f = f := by
  classical
  funext c
  let q : Fiber c := ⟨(0,c), by change 0+c=c; simp⟩
  unfold convolution
  rw [tsum_eq_single q]
  · simp [delta,q]
  · intro p hp
    by_cases h : p.val.1 = 0
    · exfalso
      apply hp
      apply Subtype.ext
      have heq : p.val.1 + p.val.2 = c := p.property
      exact Prod.ext h (by simpa [h] using heq)
    · simp [delta,h]

theorem convolution_delta_right (f : S → ℂ) : convolution f delta = f := by
  classical
  funext c
  let q : Fiber c := ⟨(c,0), by change c+0=c; simp⟩
  unfold convolution
  rw [tsum_eq_single q]
  · simp [delta,q]
  · intro p hp
    by_cases h : p.val.2 = 0
    · exfalso
      apply hp
      apply Subtype.ext
      have heq : p.val.1 + p.val.2 = c := p.property
      exact Prod.ext (by simpa [h] using heq) h
    · simp [delta,h]

#print axioms convolution_assoc
#print axioms convolution_delta_left
#print axioms convolution_delta_right

end AD470.WienerConvolution
