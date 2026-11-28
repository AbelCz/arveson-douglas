import AD470.SolverPassage
import AD470.SolverContinuity

noncomputable section
namespace AD470.CorrectionLimit
open MovingSolver FormRows SolverEnergy FormClosure SolverContinuity

/-- Both sides of the nonclosed homotopy formula pass to the limit in physical coordinates. -/
theorem pass {d : ℕ} (I : Ideal (Poly d)) (L r : ℕ)
    {u v : ℕ → MovingSolver.Fields I L r} {f g : MovingSolver.Fields I L r}
    (hu : ∀ m, Finite I L r (u m)) (hv : ∀ m, Finite I L r (v m))
    (hf : Finite I L r f) (hg : Finite I L r g)
    (huf : EnergyConverges I L r u f) (hvg : EnergyConverges I L r v g)
    (hw : ∀ m, WeakD (productHomotopy (u m)) (u m - productHomotopy (v m))) :
    WeakD (productHomotopy f) (f - productHomotopy g) := by
  have uloc m := form_local I L r _ (hu m)
  have vloc m := form_local I L r _ (finite_homotopy I L r _ (hv m))
  have floc := form_local I L r _ hf
  have gloc := form_local I L r _ (finite_homotopy I L r _ hg)
  apply weakD_closed (fun m => form_local I L r _ (finite_homotopy I L r _ (hu m)))
    (fun m => SolverPassage.local_sub (uloc m) (vloc m))
    (form_local I L r _ (finite_homotopy I L r _ hf)) (SolverPassage.local_sub floc gloc) hw
  · exact homotopy_converges I L r hu hf huf
  · exact SolverPassage.converges_sub uloc vloc floc gloc (converges I L r hu hf huf)
      (homotopy_converges I L r hv hg hvg)

end AD470.CorrectionLimit
