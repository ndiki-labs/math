module
import all Odd25LateRows
import all Erdos556External.OddAdaptivePathAdvance

namespace Erdos556External.Odd25LateDeparture
open SimpleGraph Erdos556 Erdos556.OddWindows GraphBicycles ActualOddBase
open TwoPathExtension (degree)
set_option autoImplicit false

def CycleOracle : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    101≤Fintype.card V → Fintype.card V≤201 →
    (∀ v,Odd25Ramp.minimumDegree 25 (Fintype.card V)≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd25LateRows.links (Fintype.card V) → (G.induce Dᶜ).Connected) →
    (∃ part : V→Bool,∀ a b,G.Adj a b→part a≠part b) ∨ (labelled G).HasCycleLength 51

end Erdos556External.Odd25LateDeparture
