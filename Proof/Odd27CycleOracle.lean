module
import all Odd27LateRows
import all Erdos556External.OddAdaptivePathAdvance

namespace Erdos556External.Odd27LateDeparture
open SimpleGraph Erdos556 Erdos556.OddWindows GraphBicycles ActualOddBase
open TwoPathExtension (degree)
set_option autoImplicit false

def CycleOracle : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    109≤Fintype.card V → Fintype.card V≤217 →
    (∀ v,Odd27Ramp.minimumDegree 27 (Fintype.card V)≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd27LateRows.links (Fintype.card V) → (G.induce Dᶜ).Connected) →
    (∃ part : V→Bool,∀ a b,G.Adj a b→part a≠part b) ∨ (labelled G).HasCycleLength 55

end Erdos556External.Odd27LateDeparture
