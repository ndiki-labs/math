module
import all Odd22CycleOracle
open SimpleGraph Erdos556 Erdos556.OddWindows
namespace Erdos556External.Odd22LateDeparture
open TwoPathExtension (degree)
set_option autoImplicit false

def BipartiteAdvance : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    89≤Fintype.card V → Fintype.card V≤177 →
    (∀ v,Odd22Ramp.minimumDegree 22 (Fintype.card V)≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd22LateRows.links (Fintype.card V) → (G.induce Dᶜ).Connected) →
    ∀ part : V→Bool,(∀ x y,G.Adj x y→part x≠part y) →
    ∀ {p : Nat} (P : Erdos556.OddWindows.Path G.Adj (p+1)),3≤p → p≤41 → PathExtension.Extends P

end Erdos556External.Odd22LateDeparture
