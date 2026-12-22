module
import all Odd23LateRows
import all Erdos556External.OddAdaptivePathAdvance

namespace Erdos556External.Odd23LateDeparture
open SimpleGraph Erdos556 Erdos556.OddWindows GraphBicycles ActualOddBase
open TwoPathExtension (degree)
set_option autoImplicit false

def CycleOracle : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    93≤Fintype.card V → Fintype.card V≤185 →
    (∀ v,Odd23Ramp.minimumDegree 23 (Fintype.card V)≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd23LateRows.links (Fintype.card V) → (G.induce Dᶜ).Connected) →
    (∃ part : V→Bool,∀ a b,G.Adj a b→part a≠part b) ∨ (labelled G).HasCycleLength 47

end Erdos556External.Odd23LateDeparture
