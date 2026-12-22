module
import all C45Q3FanChoices
import all C45ThreeDetourTransport

namespace Erdos556External.C45ThreeDetour

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
universe u

theorem extend {V : Type u} [Fintype V] {p δ surplus links : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ ≤ degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (one : 5 ≤ surplus)
    (stock : 35≤δ+surplus)
    (payment : 19 ≤ links+surplus) (long : 16 ≤ p) (roof : p≤42)
    (connected : ∀ D : Set V,D.ncard < links → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q :=
  C45ThreeDetourTransport.extend G C45Q3FanChoices.choose C45Q3FanChoices.mixed
    minimum margin one (by omega) payment long roof connected P Q apart

#print axioms extend
end Erdos556External.C45ThreeDetour
