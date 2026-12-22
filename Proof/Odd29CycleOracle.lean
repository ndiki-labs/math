module
import all Odd29LateRows
import all Erdos556External.OddAdaptivePathAdvance

namespace Erdos556External.Odd29LateDeparture
open SimpleGraph Erdos556 Erdos556.OddWindows GraphBicycles ActualOddBase
open TwoPathExtension (degree)
set_option autoImplicit false

def CycleOracle : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    117≤Fintype.card V → Fintype.card V≤233 →
    (∀ v,Odd29Ramp.minimumDegree 29 (Fintype.card V)≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd29LateRows.links (Fintype.card V) → (G.induce Dᶜ).Connected) →
    (∃ part : V→Bool,∀ a b,G.Adj a b→part a≠part b) ∨ (labelled G).HasCycleLength 59

end Erdos556External.Odd29LateDeparture
