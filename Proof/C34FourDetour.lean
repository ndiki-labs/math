module
import all C34FourFanCases
import all C34FourRecruit

namespace Erdos556External.C34FourDetour
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false

theorem extend {V : Type} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (floor : 5≤surplus) (credit : 30≤δ+surplus) (stock : 24≤δ) (long : 14≤p) (roof : p≤31) (slack : 16≤p ∨ Fintype.card V+6≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases standard : Extends P
  · exact Or.inl standard
  right
  by_contra detour
  obtain ⟨i,j,gap,b,c,shared⟩ := C34FourRecruit.recruit G minimum (by omega) stock long P Q apart standard detour
  exact C34FourFanCases.exclude G minimum margin floor credit stock long roof slack P Q apart standard detour b c
    shared.1 i j gap shared.2.1 shared.2.2.1 shared.2.2.2.1 shared.2.2.2.2

#print axioms extend
end Erdos556External.C34FourDetour
