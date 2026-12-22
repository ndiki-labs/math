module
import all Even20FourFanCases6
import all Even20FourRecruit6

namespace Erdos556External.Even20FourDetour6
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false

theorem extend {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+6≤4*δ)
    (stock : 36≤δ) (long : 14≤p) (roof : p≤37)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases standard : Extends P
  · exact Or.inl standard
  right
  by_contra detour
  obtain ⟨i,j,gap,b,c,shared⟩ := Even20FourRecruit6.recruit G minimum margin stock P Q apart standard detour
  exact Even20FourFanCases6.exclude G minimum margin stock long roof P Q apart standard detour b c
    shared.1 i j gap shared.2.1 shared.2.2.1 shared.2.2.2.1 shared.2.2.2.2

#print axioms extend
end Erdos556External.Even20FourDetour6
