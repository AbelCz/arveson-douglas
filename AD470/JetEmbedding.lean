import AD470.FixedComplex

noncomputable section
open scoped BigOperators Matrix
namespace AD470.JetEmbedding
open LocalKernel PowerSeriesWiener
open MvPolynomial
variable {k s : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]

def translate (a : Fin k → ℂ) : Poly k →ₐ[ℂ] Poly k :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (a i) + X i)

theorem translate_injective (a : Fin k → ℂ) : Function.Injective (translate a) := by
  have he : translate a = RationalKernelIdentity.affineSub a 1 := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [translate,RationalKernelIdentity.affineSub]
  rw [he]
  exact RationalKernelIdentity.affineSub_injective _ _ (fun _ => one_ne_zero)

theorem translate_zero_value (a : Fin k → ℂ) (p : Poly k) :
    (translate a p).coeff 0 = MvPolynomial.eval a p := by
  rw [← MvPolynomial.constantCoeff_eq,← MvPolynomial.eval_zero]
  change MvPolynomial.aeval (0 : Fin k → ℂ) (MvPolynomial.bind₁ _ p) = MvPolynomial.aeval a p
  rw [MvPolynomial.aeval_bind₁]
  simp

private theorem linear_entries (T : (Fin s → ℂ) →ₗ[ℂ] R) (x : Fin s → ℂ) :
    ∑ i, algebraMap ℂ R (x i) * T (Pi.single i 1) = T x := by
  simp only [← Algebra.smul_def,← map_smul,← map_sum]
  congr 1
  have he (i : Fin s) : x i • (Pi.single i (1:ℂ) : Fin s → ℂ) = Pi.single i (x i) := by
    funext j
    by_cases h : j=i <;> simp [Pi.single_apply,h]
  simpa only [he] using Finset.univ_sum_single x

/-- Adjoin a new polynomial slot. Each vector coefficient at the preceding
stage is converted into its actual polynomial by T. -/
def adjoin (T : (Fin s → ℂ) →ₗ[ℂ] R) (a : Fin k → ℂ) (p : Fin s → Poly k) :
    MvPolynomial (Fin k) R :=
  ∑ i, MvPolynomial.C (T (Pi.single i 1)) * MvPolynomial.map (algebraMap ℂ R) (translate a (p i))

theorem adjoin_coeff (T : (Fin s → ℂ) →ₗ[ℂ] R) (a : Fin k → ℂ) (p : Fin s → Poly k)
    (α : Fin k →₀ ℕ) : (adjoin T a p).coeff α = T (fun i => (translate a (p i)).coeff α) := by
  simp only [adjoin,MvPolynomial.coeff_sum,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_map]
  rw [← linear_entries T]
  exact Finset.sum_congr rfl fun i _ => mul_comm .. 

def adjoinLinear (T : (Fin s → ℂ) →ₗ[ℂ] R) (a : Fin k → ℂ) :
    (Fin s → Poly k) →ₗ[ℂ] MvPolynomial (Fin k) R where
  toFun := adjoin T a
  map_add' p q := by
    apply MvPolynomial.ext; intro α
    simp only [adjoin_coeff,MvPolynomial.coeff_add,Pi.add_apply,map_add]
    exact T.map_add _ _
  map_smul' z p := by
    apply MvPolynomial.ext; intro α
    simp only [RingHom.id_apply,adjoin_coeff,MvPolynomial.coeff_smul,Pi.smul_apply,map_smul]
    exact T.map_smul z _

theorem adjoin_injective (T : (Fin s → ℂ) →ₗ[ℂ] R) (hT : Function.Injective T) (a : Fin k → ℂ) :
    Function.Injective (adjoinLinear T a) := by
  intro p q h
  funext i
  apply translate_injective a
  apply MvPolynomial.ext
  intro α
  have hc := congrArg (MvPolynomial.coeff α) h
  change (adjoin T a p).coeff α = (adjoin T a q).coeff α at hc
  simp only [adjoin_coeff] at hc
  exact congrFun (hT hc) i

/-- The differential at the center is the constant coefficient in the last
slot, with all preceding frozen-slot evaluations still present. -/
theorem adjoin_vacuum (T : (Fin s → ℂ) →ₗ[ℂ] R) (a : Fin k → ℂ) (p : Fin s → Poly k) :
    MvPolynomial.constantCoeff (adjoin T a p) = T (fun i => MvPolynomial.eval a (p i)) := by
  simp only [MvPolynomial.constantCoeff_eq,adjoin_coeff,translate_zero_value]

/-- Coordinates of one fixed finite space faithfully represented in independent
polynomial slots. Each extension adds one slot over the previous coefficient ring. -/
structure Realization (s : ℕ) where
  carrier : Type
  [ring : CommRing carrier]
  [alg : Algebra ℂ carrier]
  T : (Fin s → ℂ) →ₗ[ℂ] carrier
  injective : Function.Injective T

attribute [instance] Realization.ring Realization.alg

def scalar : Realization 1 where
  carrier := ℂ
  T := LinearMap.proj 0
  injective := by
    intro x y h
    funext i
    rw [Subsingleton.elim i 0]
    exact h

def extend (P : FixedComplex.Differential k) (F : Realization P.target)
    (hP : Function.Injective (FixedComplex.combination P)) (a : Fin k → ℂ) :
    Realization P.source where
  carrier := MvPolynomial (Fin k) F.carrier
  T := (adjoinLinear F.T a).comp (FixedComplex.combination P)
  injective := (adjoin_injective _ F.injective _).comp hP

/-- The frozen nested-polynomial model for the very same sequence of finite
spaces at every center. Translation may change its norm while preserving injectivity. -/
def frozen (I : Ideal (Poly k)) (L₁ : ℕ) (a : Fin k → ℂ) :
    (n : ℕ) → Realization (FixedComplex.sequence I L₁ n).source
  | 0 => extend _ scalar (FixedComplex.combination_first_injective I L₁) a
  | n+1 => extend _ (frozen I L₁ a n) (FixedComplex.combination_next_injective _ _) a

theorem extension_at_zero (P : FixedComplex.Differential k) (F : Realization P.target)
    (hP : Function.Injective (FixedComplex.combination P)) (a : Fin k → ℂ) (v : Fin P.source → ℂ) :
    MvPolynomial.constantCoeff ((extend P F hP a).T v) =
      F.T ((P.matrix.map (MvPolynomial.eval a)).mulVec v) := by
  change MvPolynomial.constantCoeff (adjoin F.T a (FixedComplex.combination P v)) = _
  rw [adjoin_vacuum]
  apply congrArg F.T
  funext i
  change MvPolynomial.eval a (∑ l, v l • P.matrix i l) = ∑ l, MvPolynomial.eval a (P.matrix i l)*v l
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [MvPolynomial.smul_eq_C_mul,map_mul,MvPolynomial.eval_C,mul_comm]

end AD470.JetEmbedding
