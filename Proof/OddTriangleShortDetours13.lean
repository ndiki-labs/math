module
import all OddTriangleSixDetour13
import all OddTriangleFreeDetours13

namespace Erdos556External.OddTriangleShortDetours13
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
universe u

theorem extend {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+13≤4*δ)
    (room : p+15≤2*δ)
    (triangleFree : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (qLow : 3≤q) (qHigh : q≤6)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  by_cases six : q=6
  · subst q
    exact OddTriangleSixDetour13.extend G minimum margin room triangleFree P Q apart
  exact OddTriangleFreeDetours13.extend G minimum margin triangleFree qLow (by omega) P Q apart

#print axioms extend
end Erdos556External.OddTriangleShortDetours13
