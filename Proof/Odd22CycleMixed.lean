module
import all Odd22DegreeBook
import all Odd27ShortBicycle9
import all Odd33CycleMixed
import all C36ShortConnectivity18
import all C36BicycleGrowth
import all Erdos556External.TriangleEvenCycle116

namespace Erdos556External.Odd22CycleMixed
open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension
open TwoPathExtension (degree)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000

def Ordinary : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (s : Fin 178),
    Fintype.card V+1=s.val → 89≤s.val →
    (∀ v,Odd22Ramp.minimumDegree 22 s.val-1≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd22LateRows.links s.val-1 → (G.induce Dᶜ).Connected) →
    ∀ {p : Nat} (P : Path G.Adj (p+1)),16≤p → p≤42 → Extends P

def Triangle : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (s : Fin 178),
    Fintype.card V=s.val → 89≤s.val →
    (∀ v,Odd22Ramp.minimumDegree 22 s.val≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd22LateRows.links s.val → (G.induce Dᶜ).Connected) →
    ∀ {t p : Nat} (T : OddBase G t) (B : Bicycle T p),2≤t →
    p+t+1<45 → Extends B.standardDeleted

end Erdos556External.Odd22CycleMixed
