module
import all Odd26LateRows
import all Erdos556External.OddAdaptivePathAdvance

namespace Erdos556External.Odd26LateDeparture
open SimpleGraph Erdos556 Erdos556.OddWindows GraphBicycles ActualOddBase
open TwoPathExtension (degree)
set_option autoImplicit false

def CycleOracle : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    105≤Fintype.card V → Fintype.card V≤209 →
    (∀ v,Odd26Ramp.minimumDegree 26 (Fintype.card V)≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd26LateRows.links (Fintype.card V) → (G.induce Dᶜ).Connected) →
    (∃ part : V→Bool,∀ a b,G.Adj a b→part a≠part b) ∨ (labelled G).HasCycleLength 53

end Erdos556External.Odd26LateDeparture
