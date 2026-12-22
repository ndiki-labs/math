module
import all Odd19LateRows
import all Erdos556External.OddAdaptivePathAdvance

namespace Erdos556External.Odd19LateDeparture
open SimpleGraph Erdos556 Erdos556.OddWindows GraphBicycles ActualOddBase
open TwoPathExtension (degree)
set_option autoImplicit false

def CycleOracle : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    77≤Fintype.card V → Fintype.card V≤153 →
    (∀ v,Odd19Ramp.minimumDegree 19 (Fintype.card V)≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd19LateRows.links (Fintype.card V) → (G.induce Dᶜ).Connected) →
    (∃ part : V→Bool,∀ a b,G.Adj a b→part a≠part b) ∨ (labelled G).HasCycleLength 39

end Erdos556External.Odd19LateDeparture
