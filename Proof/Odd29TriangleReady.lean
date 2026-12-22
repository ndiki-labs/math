module
import all Odd29TriangleDeparture
import all Odd29TriangleClose8
import all Odd29TriangleVeryShort8

namespace Erdos556External.Odd29TriangleReady
open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents PathExtension
open TwoPathExtension (degree)
set_option autoImplicit false

theorem extend {V : Type} [Fintype V] (G : SimpleGraph V) (s : Fin 234)
    (order : Fintype.card V=s.val) (lo : 117≤s.val)
    (minimum : ∀ v,Odd29Ramp.minimumDegree 29 s.val≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<Odd29LateRows.links s.val → (G.induce Dᶜ).Connected)
    {t p : Nat} (T : OddBase G t) (B : Bicycle T p) (nontriangle : 2≤t)
    (before : p+t+1<59) : Extends B.standardDeleted :=
  Odd29TriangleDeparture.extend G s order lo Odd29TriangleVeryShort8.extend Odd29TriangleClose8.close_detour
    minimum connected T B nontriangle before

#print axioms extend
end Erdos556External.Odd29TriangleReady
