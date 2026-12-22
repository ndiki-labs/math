module
import all Odd19CycleOracle
open SimpleGraph Erdos556 Erdos556.OddWindows
namespace Erdos556External.Odd19LateDeparture
open TwoPathExtension (degree)
set_option autoImplicit false

def BipartiteAdvance : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    77≤Fintype.card V → Fintype.card V≤153 →
    (∀ v,Odd19Ramp.minimumDegree 19 (Fintype.card V)≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd19LateRows.links (Fintype.card V) → (G.induce Dᶜ).Connected) →
    ∀ part : V→Bool,(∀ x y,G.Adj x y→part x≠part y) →
    ∀ {p : Nat} (P : Erdos556.OddWindows.Path G.Adj (p+1)),3≤p → p≤35 → PathExtension.Extends P

end Erdos556External.Odd19LateDeparture
