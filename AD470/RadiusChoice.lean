import Std

namespace AD470

/-- If a root obstructs at most one candidate radius, more distinct candidates
than roots suffice. Root multiplicities are allowed. -/
theorem exists_unobstructed {ρ ζ : Type} (hits : ζ → ρ → Prop)
    (roots : List ζ) (radii : List ρ) (hn : radii.Nodup)
    (hcount : roots.length < radii.length)
    (hone : ∀ z ∈ roots, ∀ r ∈ radii, ∀ s ∈ radii,
      hits z r → hits z s → r = s) :
    ∃ r ∈ radii, ∀ z ∈ roots, ¬ hits z r := by
  classical
  induction roots generalizing radii with
  | nil =>
    cases radii with
    | nil => simp at hcount
    | cons r rs => exact ⟨r, by simp, by simp⟩
  | cons z zs ih =>
    by_cases hex : ∃ r ∈ radii, hits z r
    · obtain ⟨r, hr, hz⟩ := hex
      have hlen : zs.length < (radii.erase r).length := by
        rw [List.length_erase_of_mem hr]
        simp at hcount
        omega
      obtain ⟨s, hs, hall⟩ := ih (radii.erase r) (hn.erase r) hlen
        (fun a ha b hb c hc => hone a (by simp [ha]) b (List.mem_of_mem_erase hb)
          c (List.mem_of_mem_erase hc))
      refine ⟨s, List.mem_of_mem_erase hs, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with h | h
      · subst a
        intro hz'
        have heq := hone z (by simp) s (List.mem_of_mem_erase hs) r hr hz' hz
        exact ((hn.mem_erase_iff.mp hs).1) heq
      · exact hall a h
    · obtain ⟨r, hr, hall⟩ := ih radii hn (by simp at hcount; omega)
        (fun a ha => hone a (by simp [ha]))
      refine ⟨r, hr, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with h | h
      · subst a
        exact fun hz => hex ⟨r, hr, hz⟩
      · exact hall a h

#print axioms exists_unobstructed
end AD470
