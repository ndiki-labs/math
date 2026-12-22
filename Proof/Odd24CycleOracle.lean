module
import all Odd24LateRows
import all Erdos556External.OddAdaptivePathAdvance

namespace Erdos556External.Odd24LateDeparture
open SimpleGraph Erdos556 Erdos556.OddWindows GraphBicycles ActualOddBase
open TwoPathExtension (degree)
set_option autoImplicit false

def CycleOracle : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    97≤Fintype.card V → Fintype.card V≤193 →
    (∀ v,Odd24Ramp.minimumDegree 24 (Fintype.card V)≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd24LateRows.links (Fintype.card V) → (G.induce Dᶜ).Connected) →
    (∃ part : V→Bool,∀ a b,G.Adj a b→part a≠part b) ∨ (labelled G).HasCycleLength 49

end Erdos556External.Odd24LateDeparture
