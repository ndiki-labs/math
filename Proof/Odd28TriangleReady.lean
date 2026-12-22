module
import all Odd28TriangleDeparture
import all Odd28TriangleCloseFar10

namespace Erdos556External.Odd28TriangleReady
open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents PathExtension
open TwoPathExtension (degree)
set_option autoImplicit false

theorem extend {V : Type} [Fintype V] (G : SimpleGraph V) (s : Fin 226)
    (order : Fintype.card V=s.val) (lo : 113≤s.val)
    (minimum : ∀ v,Odd28Ramp.minimumDegree 28 s.val≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<Odd28LateRows.links s.val → (G.induce Dᶜ).Connected)
    {t p : Nat} (T : OddBase G t) (B : Bicycle T p) (nontriangle : 2≤t)
    (before : p+t+1<57) : Extends B.standardDeleted :=
  Odd28TriangleDeparture.extend G s order lo Odd28TriangleCloseFar10.close_detour
    minimum connected T B nontriangle before

#print axioms extend
end Erdos556External.Odd28TriangleReady
