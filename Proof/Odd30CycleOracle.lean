module
import all Odd30LateRows
import all Erdos556External.OddAdaptivePathAdvance

namespace Erdos556External.Odd30LateDeparture
open SimpleGraph Erdos556 Erdos556.OddWindows GraphBicycles ActualOddBase
open TwoPathExtension (degree)
set_option autoImplicit false

def CycleOracle : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    121≤Fintype.card V → Fintype.card V≤241 →
    (∀ v,Odd30Ramp.minimumDegree 30 (Fintype.card V)≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd30LateRows.links (Fintype.card V) → (G.induce Dᶜ).Connected) →
    (∃ part : V→Bool,∀ a b,G.Adj a b→part a≠part b) ∨ (labelled G).HasCycleLength 61

end Erdos556External.Odd30LateDeparture
