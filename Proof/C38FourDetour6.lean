module
import all C38FourFanCases6
import all C38FourRecruit6

namespace Erdos556External.C38FourDetour6
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false

theorem extend {V : Type} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (floor : 6≤surplus) (credit : 39≤δ+surplus) (stock : 27≤δ) (long : 14≤p) (roof : p≤35)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases standard : Extends P
  · exact Or.inl standard
  right
  by_contra detour
  obtain ⟨i,j,gap,b,c,shared⟩ := C38FourRecruit6.recruit G minimum (by omega) stock long P Q apart standard detour
  exact C38FourFanCases6.exclude G minimum margin floor credit stock long roof P Q apart standard detour b c
    shared.1 i j gap shared.2.1 shared.2.2.1 shared.2.2.2.1 shared.2.2.2.2

#print axioms extend
end Erdos556External.C38FourDetour6
