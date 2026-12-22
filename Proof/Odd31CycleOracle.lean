module
import all Odd31Numbers
import all Erdos556External.OddAdaptivePathAdvance

namespace Erdos556External.Odd31LateDeparture
open SimpleGraph Erdos556 Erdos556.OddWindows GraphBicycles ActualOddBase
open TwoPathExtension (degree)
set_option autoImplicit false

def CycleOracle : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    125≤Fintype.card V → Fintype.card V≤249 →
    (∀ v,Odd31Ramp.minimumDegree 31 (Fintype.card V)≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd31LateRows.links (Fintype.card V) → (G.induce Dᶜ).Connected) →
    (∃ part : V→Bool,∀ a b,G.Adj a b→part a≠part b) ∨ (labelled G).HasCycleLength 63

end Erdos556External.Odd31LateDeparture
