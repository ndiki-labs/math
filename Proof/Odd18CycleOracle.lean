module
import all Odd18LateRows
import all Erdos556External.OddAdaptivePathAdvance

namespace Erdos556External.Odd18LateDeparture
open SimpleGraph Erdos556 Erdos556.OddWindows GraphBicycles ActualOddBase
open TwoPathExtension (degree)
set_option autoImplicit false

def CycleOracle : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    73≤Fintype.card V → Fintype.card V≤145 →
    (∀ v,Odd18Ramp.minimumDegree 18 (Fintype.card V)≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd18LateRows.links (Fintype.card V) → (G.induce Dᶜ).Connected) →
    (∃ part : V→Bool,∀ a b,G.Adj a b→part a≠part b) ∨ (labelled G).HasCycleLength 37

end Erdos556External.Odd18LateDeparture
