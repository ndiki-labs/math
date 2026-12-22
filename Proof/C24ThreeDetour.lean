module
import all C32Q3FanChoices
import all C24ThreeDetourTransport

namespace Erdos556External.C24ThreeDetour

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
universe u

theorem extend {V : Type u} [Fintype V] {p δ surplus links : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ ≤ degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (one : 1 ≤ surplus)
    (degreeFloor : 17≤δ) (stock : 21≤δ+surplus)
    (payment : 15≤links+surplus) (long : 16 ≤ p) (roof : p≤21)
    (connected : ∀ D : Set V,D.ncard < links → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (i j : Fin (p+1)) (gap : i.val+8 ≤ j.val) (narrow : surplus≤2 → j.val ≤ i.val+8)
    (enter : G.Adj (P.vertex i) (Q.vertex 0)) (leave : G.Adj (Q.vertex 3) (P.vertex j)) :
    Extends P ∨ OutsideExtension P Q :=
  C24ThreeDetourTransport.extend G (fun mode a b c d => C32Q3FanChoices.choose mode a b c d)
    (fun mirror wing rim joined => C32Q3FanChoices.mixed mirror wing rim joined)
    minimum margin one degreeFloor stock payment long roof connected P Q apart i j gap narrow enter leave

#print axioms extend
end Erdos556External.C24ThreeDetour
