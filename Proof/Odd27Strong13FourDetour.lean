module
import all Odd27Strong13FourFanCases
import all Even21StrongFourRecruit

namespace Erdos556External.Odd27Strong13FourDetour
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false

theorem extend {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+13≤4*δ)
    (stock : 34≤δ) (long : 14≤p) (roof : p≤52)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases standard : Extends P
  · exact Or.inl standard
  right
  by_contra detour
  obtain ⟨i,j,gap,b,c,shared⟩ := Even21StrongFourRecruit.recruit G minimum (by omega) (by omega) P Q apart standard detour
  exact Odd27Strong13FourFanCases.exclude G minimum margin stock long roof P Q apart standard detour b c
    shared.1 i j gap shared.2.1 shared.2.2.1 shared.2.2.2.1 shared.2.2.2.2

#print axioms extend
end Erdos556External.Odd27Strong13FourDetour
