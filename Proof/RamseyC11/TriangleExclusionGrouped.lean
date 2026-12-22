module
import all RamseyC11.ShortTriangleEars.Part01
import all RamseyC11.SevenEdgeEars.Part08
import all RamseyC11.EightEdgeEars.Part11

namespace RamseyC11

open RamseyC9

/-- The hereditary edge loss forces an ear on any triangle in a
four-clique-free minimal density counterexample. The verified attachment
certificates rule out each possible length. -/
theorem MinimalDensityCounterexample.no_triangle_of_no_four {G : Graph n}
    (h : MinimalDensityCounterexample G) (noFour : ¬ G.ContainsClique 4) :
    ¬ G.ContainsClique 3 := by
  rintro ⟨c,inj,complete⟩
  obtain ⟨A⟩ := exists_attachmentFrame c inj
  have noEight := no_triangle_eight_ear h A noFour complete
  have noSeven := no_triangle_seven_ear h A noFour complete noEight
  have noSix := no_triangle_sixth_ear h A noFour complete (fun k lo hi => by
    rcases (show k=5 ∨ k=6 by omega) with rfl|rfl
    · exact noSeven
    · exact noEight)
  have noFive := no_triangle_short_ear h A noFour complete (.inr rfl) (fun k lo hi => by
    rcases (show k=4 ∨ k=5 ∨ k=6 by omega) with rfl|rfl|rfl
    · exact noSix
    · exact noSeven
    · exact noEight)
  have noShort := no_triangle_short_ear h A noFour complete (.inl rfl) (fun k lo hi => by
    rcases (show k=3 ∨ k=4 ∨ k=5 ∨ k=6 by omega) with rfl|rfl|rfl|rfl
    · exact noFive
    · exact noSix
    · exact noSeven
    · exact noEight)
  obtain ⟨k,lo,hi,ear⟩ := triangle_has_ear_through_eight h A complete noFour
  rcases (show k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact noShort ear
  · exact noFive ear
  · exact noSix ear
  · exact noSeven ear
  · exact noEight ear

#print axioms MinimalDensityCounterexample.no_triangle_of_no_four

end RamseyC11
