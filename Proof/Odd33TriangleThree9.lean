module
import all Odd33TriangleThreeRecruit9
import all Odd33TriangleDouble9

namespace Erdos556External.Odd33TriangleThree9
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
universe u

theorem extend {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+9≤4*δ) (stock : p+17≤2*δ)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases standard : Extends P
  · exact Or.inl standard
  right
  by_contra detour
  obtain ⟨fan⟩ := Odd33TriangleThreeRecruit9.recruit G minimum margin free P Q apart
    standard detour 0 (by decide) (by decide)
  exact Odd33TriangleDouble9.reject_fan G P Q apart minimum margin stock free standard detour
    (by decide) 0 fan

#print axioms extend
end Erdos556External.Odd33TriangleThree9
