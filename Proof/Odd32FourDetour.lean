module
import all Odd32FourFanCases
import all Odd32FourRecruit

namespace Erdos556External.Odd32FourDetour
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false

theorem extend {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+11≤4*δ)
    (stock : 40≤δ) (_long : 10≤p) (roof : p≤62)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases standard : Extends P
  · exact Or.inl standard
  right
  by_contra detour
  obtain ⟨i,j,gap,b,c,shared⟩ := Odd32FourRecruit.recruit G minimum margin stock P Q apart standard detour
  exact Odd32FourFanCases.exclude G minimum margin stock roof P Q apart standard detour b c
    shared.1 i j gap shared.2.1 shared.2.2.1 shared.2.2.2.1 shared.2.2.2.2

#print axioms extend
end Erdos556External.Odd32FourDetour
