module
import all Odd18CycleOracle
open SimpleGraph Erdos556 Erdos556.OddWindows
namespace Erdos556External.Odd18LateDeparture
open TwoPathExtension (degree)
set_option autoImplicit false

def BipartiteAdvance : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    73≤Fintype.card V → Fintype.card V≤145 →
    (∀ v,Odd18Ramp.minimumDegree 18 (Fintype.card V)≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd18LateRows.links (Fintype.card V) → (G.induce Dᶜ).Connected) →
    ∀ part : V→Bool,(∀ x y,G.Adj x y→part x≠part y) →
    ∀ {p : Nat} (P : Erdos556.OddWindows.Path G.Adj (p+1)),3≤p → p≤33 → PathExtension.Extends P

end Erdos556External.Odd18LateDeparture
