module
import all Odd28LateRows
import all Erdos556External.OddAdaptivePathAdvance

namespace Erdos556External.Odd28LateDeparture
open SimpleGraph Erdos556 Erdos556.OddWindows GraphBicycles ActualOddBase
open TwoPathExtension (degree)
set_option autoImplicit false

def CycleOracle : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    113≤Fintype.card V → Fintype.card V≤225 →
    (∀ v,Odd28Ramp.minimumDegree 28 (Fintype.card V)≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd28LateRows.links (Fintype.card V) → (G.induce Dᶜ).Connected) →
    (∃ part : V→Bool,∀ a b,G.Adj a b→part a≠part b) ∨ (labelled G).HasCycleLength 57

end Erdos556External.Odd28LateDeparture
