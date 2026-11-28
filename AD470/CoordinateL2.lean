import AD470.ProductKernel

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace AD470.CoordinateL2
open ProductKernel GaussianKernelBounds FrozenTransport FixedComplex
variable {k : ℕ}

private theorem finite_slice_generic {X V : Type*} [MeasurableSpace X] [MeasurableSpace V]
    (q : X → V → ℝ) (hq : Measurable (Function.uncurry q)) (hn : ∀ x v, 0 ≤ q x v)
    (f : X → V) (hf : Measurable f) (e : ℂ → X) (he : Measurable e)
    (hy : (∫⁻ z, ENNReal.ofReal (q (e z) (f (e z)))^2 ∂area) < ⊤) :
    MemLp (fun z => q (e z) (f (e z))) 2 area :=
  length_memLp area (fun z => q (e z) (f (e z))) (hq.comp (he.prodMk (hf.comp he)))
    (fun z => hn (e z) (f (e z))) hy

private theorem finite_slice (I : Ideal (Poly (k+1))) (L n : ℕ) (j : Fin (k+1)) (y : Coord k)
    (f : Coord (k+1) → Fin (sequence I L n).source → ℂ) (hf : Measurable f)
    (hy : (∫⁻ z, energy I L n f (insert j z y) ∂area) < ⊤) :
    MemLp (fun z => length I L n (insert j z y) (f (insert j z y))) 2 area := by
  have hn (x v) : 0 ≤ length I L n x v := Real.sqrt_nonneg (movingSq I L x n v)
  have he : Measurable (fun z => insert j z y) :=
    (measurable_insert j).comp (measurable_id.prodMk measurable_const)
  exact finite_slice_generic (length I L n) (measurable_length I L n) hn f hf _ he hy

theorem slice_integrable (I : Ideal (Poly (k+1))) (L n : ℕ) (j : Fin (k+1)) (K : Kind)
    (f : Coord (k+1) → Fin (sequence I L n).source → ℂ) (hf : Measurable f) (y : Coord k)
    (hy : (∫⁻ z, energy I L n f (insert j z y) ∂area) < ⊤) :
    ∀ᵐ z ∂area, Integrable (fun w => K.kernel z w • f (insert j w y)) area := by
  let g (z : ℂ) := f (insert j z y)
  have hg : Measurable g := hf.comp ((measurable_insert j).comp (measurable_id.prodMk measurable_const))
  have hm : MemLp (fun z => GaussianTwist.fiber I L n (FrozenLineKernel.line (base j y) j z) (g z)) 2 area := by
    simp only [line_length]
    exact finite_slice I L n j y f hf hy
  exact (FrozenLineKernel.line_operator I L n (base j y) j K g hg hm).1

theorem slice_bound (I : Ideal (Poly (k+1))) (L n : ℕ) (j : Fin (k+1)) (K : Kind)
    (f : Coord (k+1) → Fin (sequence I L n).source → ℂ) (hf : Measurable f) (y : Coord k)
    (hy : (∫⁻ z, energy I L n f (insert j z y) ∂area) < ⊤) :
    (∫⁻ z, energy I L n (operator K j f) (insert j z y) ∂area) ≤
      (ENNReal.ofReal (growthConstant I L n) * ENNReal.ofReal (mass (growthDegree I L n) K.q))^2 *
      ∫⁻ z, energy I L n f (insert j z y) ∂area := by
  let g (z : ℂ) := f (insert j z y)
  have hg : Measurable g := hf.comp ((measurable_insert j).comp (measurable_id.prodMk measurable_const))
  have hm : MemLp (fun z => GaussianTwist.fiber I L n (FrozenLineKernel.line (base j y) j z) (g z)) 2 area := by
    simp only [line_length]
    exact finite_slice I L n j y f hf hy
  have he := (FrozenLineKernel.line_operator I L n (base j y) j K g hg hm).2.2
  simp only [line_length] at he
  simp only [energy,operator_insert]
  exact he

/-- The squared estimate now uses the full product of normalized planar areas. -/
theorem coordinate_bound (I : Ideal (Poly (k+1))) (L n : ℕ) (j : Fin (k+1)) (K : Kind)
    (f : Coord (k+1) → Fin (sequence I L n).source → ℂ) (hf : Measurable f)
    (hin : (∫⁻ x, energy I L n f x ∂flat (k+1)) < ⊤) :
    (∫⁻ x, energy I L n (operator K j f) x ∂flat (k+1)) ≤
      (ENNReal.ofReal (growthConstant I L n) * ENNReal.ofReal (mass (growthDegree I L n) K.q))^2 *
      ∫⁻ x, energy I L n f x ∂flat (k+1) :=
  assemble_slices j _ _ (measurable_energy I L n _ hf)
    (measurable_energy I L n _ (measurable_operator K j f hf)) _ hin (slice_bound I L n j K f hf)

end AD470.CoordinateL2
