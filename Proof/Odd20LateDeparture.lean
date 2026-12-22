module
import all Odd20CycleOracle
open SimpleGraph Erdos556 Erdos556.OddWindows
namespace Erdos556External.Odd20LateDeparture
open TwoPathExtension (degree)
set_option autoImplicit false

def BipartiteAdvance : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    81≤Fintype.card V → Fintype.card V≤161 →
    (∀ v,Odd20Ramp.minimumDegree 20 (Fintype.card V)≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd20LateRows.links (Fintype.card V) → (G.induce Dᶜ).Connected) →
    ∀ part : V→Bool,(∀ x y,G.Adj x y→part x≠part y) →
    ∀ {p : Nat} (P : Erdos556.OddWindows.Path G.Adj (p+1)),3≤p → p≤37 → PathExtension.Extends P

end Erdos556External.Odd20LateDeparture
