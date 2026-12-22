module
import all Odd20LateRows
import all Erdos556External.OddAdaptivePathAdvance

namespace Erdos556External.Odd20LateDeparture
open SimpleGraph Erdos556 Erdos556.OddWindows GraphBicycles ActualOddBase
open TwoPathExtension (degree)
set_option autoImplicit false

def CycleOracle : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    81≤Fintype.card V → Fintype.card V≤161 →
    (∀ v,Odd20Ramp.minimumDegree 20 (Fintype.card V)≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd20LateRows.links (Fintype.card V) → (G.induce Dᶜ).Connected) →
    (∃ part : V→Bool,∀ a b,G.Adj a b→part a≠part b) ∨ (labelled G).HasCycleLength 41

end Erdos556External.Odd20LateDeparture
