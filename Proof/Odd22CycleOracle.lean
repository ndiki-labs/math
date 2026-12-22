module
import all Odd22LateRows
import all Erdos556External.OddAdaptivePathAdvance

namespace Erdos556External.Odd22LateDeparture
open SimpleGraph Erdos556 Erdos556.OddWindows GraphBicycles ActualOddBase
open TwoPathExtension (degree)
set_option autoImplicit false

def CycleOracle : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    89≤Fintype.card V → Fintype.card V≤177 →
    (∀ v,Odd22Ramp.minimumDegree 22 (Fintype.card V)≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd22LateRows.links (Fintype.card V) → (G.induce Dᶜ).Connected) →
    (∃ part : V→Bool,∀ a b,G.Adj a b→part a≠part b) ∨ (labelled G).HasCycleLength 45

end Erdos556External.Odd22LateDeparture
