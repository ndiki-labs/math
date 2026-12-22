module
import all Odd34TriangleFiveNoFans10
import all Odd34TriangleDouble10

namespace Erdos556External.Odd34TriangleFive10

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open ThreeSegmentFan (Exterior)
set_option autoImplicit false
universe u

theorem extend {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+10≤4*δ)
    (stock : p+17≤2*δ) (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases standard : Extends P
  · exact Or.inl standard
  right
  by_contra detour
  apply Odd34TriangleFiveNoFans10.impossible G P Q apart minimum margin stock free standard detour
  intro h fit found
  obtain ⟨fan⟩ := found
  exact Odd34TriangleDouble10.reject_fan G P Q apart minimum margin stock free standard detour
    (Or.inl rfl) ⟨h,by omega⟩ fan

#print axioms extend
end Erdos556External.Odd34TriangleFive10
