module
import all C20Q3FanChoices
import all C20ThreeDetourTransport

namespace Erdos556External.C20ThreeDetour

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
universe u

theorem extend_without_anchors {V : Type u} [Fintype V] {p δ surplus links : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ ≤ degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (one : 1 ≤ surplus)
    (degreeFloor : 14≤δ) (stock : 20≤δ+surplus)
    (payment : 15≤links+surplus) (long : 14 ≤ p) (roof : p≤17)
    (connected : ∀ D : Set V,D.ncard < links → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q :=
  C20ThreeDetourTransport.extend G (fun mode a b c d => C20Q3FanChoices.choose mode a b c d)
    (fun mirror wing rim joined => C20Q3FanChoices.mixed mirror wing rim joined)
    minimum margin one degreeFloor stock payment long roof connected P Q apart

#print axioms extend_without_anchors

theorem extend {V : Type u} [Fintype V] {p δ surplus links : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ ≤ degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (one : 1 ≤ surplus)
    (degreeFloor : 14≤δ) (stock : 20≤δ+surplus)
    (payment : 15≤links+surplus) (long : 14 ≤ p) (roof : p≤17)
    (connected : ∀ D : Set V,D.ncard < links → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (i j : Fin (p+1)) (_gap : i.val+8 ≤ j.val) (_narrow : surplus≤2 → j.val ≤ i.val+8)
    (_enter : G.Adj (P.vertex i) (Q.vertex 0)) (_leave : G.Adj (Q.vertex 3) (P.vertex j)) :
    Extends P ∨ OutsideExtension P Q :=
  extend_without_anchors G minimum margin one degreeFloor stock payment long roof connected P Q apart

#print axioms extend
end Erdos556External.C20ThreeDetour
