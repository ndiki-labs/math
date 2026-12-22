module
import all C43FourCases
import all C32FourRecruit

namespace Erdos556External.C43FourDetour
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false

theorem extend {V : Type} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (floor : 1≤surplus) (stock : 28≤δ) (credit : 40≤δ+surplus) (long : 16≤p) (roof : p≤40)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases standard : Extends P
  · exact Or.inl standard
  right
  by_contra detour
  obtain ⟨i,j,gap,b,c,shared⟩ := C32FourRecruit.recruit G minimum margin (by omega) (by omega) P Q apart standard detour
  exact C43FourCases.exclude G minimum margin floor stock credit long roof P Q apart standard detour b c
    shared.1 i j gap shared.2.1 shared.2.2.1 shared.2.2.2.1 shared.2.2.2.2

#print axioms extend
end Erdos556External.C43FourDetour
