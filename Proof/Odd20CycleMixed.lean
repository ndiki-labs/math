module
import all Odd20LateRows
import all Odd27ShortBicycle9
import all Odd33CycleMixed
import all C36ShortConnectivity18
import all C36BicycleGrowth
import all Erdos556External.TriangleEvenCycle116

namespace Erdos556External.Odd20CycleMixed
open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension
open TwoPathExtension (degree)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000

def Ordinary : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (s : Fin 162),
    Fintype.card V+1=s.val → 81≤s.val →
    (∀ v,Odd20Ramp.minimumDegree 20 s.val-1≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd20LateRows.links s.val-1 → (G.induce Dᶜ).Connected) →
    ∀ {p : Nat} (P : Path G.Adj (p+1)),16≤p → p≤38 → Extends P

def Triangle : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (s : Fin 162),
    Fintype.card V=s.val → 81≤s.val →
    (∀ v,Odd20Ramp.minimumDegree 20 s.val≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd20LateRows.links s.val → (G.induce Dᶜ).Connected) →
    ∀ {t p : Nat} (T : OddBase G t) (B : Bicycle T p),2≤t →
    p+t+1<41 → Extends B.standardDeleted

end Erdos556External.Odd20CycleMixed
