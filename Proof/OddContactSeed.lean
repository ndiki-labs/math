module
import all C13TriangleBook

namespace Erdos556External.OddContactSeed
open Erdos556 RamseyC9 OddContactPath
open ActualOddBase ActualCoreComponents
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 32768

variable {n d : Nat} {G : Graph n} {L : List (Fin n)}

private theorem seed (once : L.Nodup) (minimum : ∀ x∈L,d≤G.degreeIn L x)
    (stock : 2≤d) (size : L.length≤4*d)
    (odd : ¬∃ part : {v : Fin n // v∈L}→Bool,∀ x y : {v : Fin n // v∈L},
        G.Adj x.val y.val → part x≠part y) :
    ∃ k,3≤k ∧ k≤7 ∧ k%2=1 ∧ Has G L k := by
  classical
  let V:={v : Fin n // v∈L}
  let H : SimpleGraph V:=(InitialCoreConnectivity.actualGraph G).induce {v|v∈L}
  let e:=Fintype.equivFin V
  let J:=labelled H
  have nonbip : ¬J.Bipartite := by
    rintro ⟨part,proper⟩
    apply odd
    refine ⟨fun v=>part (e v),?_⟩
    intro x y h
    apply proper (e x) (e y)
    change H.Adj (e.symm (e x)) (e.symm (e y))
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact h
  obtain ⟨g,⟨C⟩⟩:=(c9General% RamseyC9.Graph.shortestOddCycle_of_nonbipartite) nonbip
  have lowDegree (v) : d≤J.degreeIn (List.finRange (Fintype.card V)) v := by
    unfold J
    rw [labelled_degree]
    have same := family_degree G L once (e.symm v)
    have sameCard {α : Type} (left right : Fintype α) :
        @Fintype.card α left = @Fintype.card α right :=
      (@Nat.card_eq_fintype_card α left).symm.trans (@Nat.card_eq_fintype_card α right)
    exact (minimum _ (e.symm v).property).trans_eq (same.symm.trans (sameCard _ _))
  have ord : Fintype.card V=L.length := family_order L once
  have lower:=((c9General% RamseyC9.Graph.ShortestOddCycle.lengthGe) C)
  have isOdd:=((c9General% RamseyC9.Graph.ShortestOddCycle.odd) C)
  have small : g≤7 := by
    by_contra large
    have bound : (d-2+2)*g≤2*Fintype.card V :=
      (c9General% RamseyC9.Graph.ShortestOddCycle.degree_le_twice_order) C
        (by omega) (by intro v;have h:=lowDegree v;omega)
    rw [show d-2+2=d by omega] at bound
    have many := Nat.mul_le_mul_left d (by omega : 9≤g)
    omega
  let P:Fin g→Fin (Fintype.card V):=(c9General% RamseyC9.Graph.ShortestOddCycle.cycle) C
  have once : Function.Injective P:=(c9General% RamseyC9.Graph.ShortestOddCycle.injective) C
  exact ⟨g,by omega,small,by omega,fun i=>(e.symm (P i)).val,
    Subtype.val_injective.comp (e.symm.injective.comp once),fun i=>(e.symm (P i)).property,
    (c9General% RamseyC9.Graph.ShortestOddCycle.rim) C⟩


theorem rimTo {h : Nat} (minimumTarget : 7≤h) (oddTarget : h%2=1) (once : L.Nodup) (minimum : ∀ x∈L,d≤G.degreeIn L x)
    (stock : 2≤d) (size : L.length≤4*d) (tri : TriangleFree G L)
    (odd : ¬∃ part : {v : Fin n // v∈L}→Bool,∀ x y : {v : Fin n // v∈L},
        G.Adj x.val y.val → part x≠part y)
    (absent : ¬Has G L (h+2)) : ∃ c,5≤c ∧ c≤h ∧ c%2=1 ∧ Nonempty (Rim G L c) := by
  classical
  obtain ⟨k,lo,hi,oddK,ring⟩:=seed once minimum stock size odd
  let f (l : Nat) := l%2=1 ∧ 3≤l ∧ Has G L l
  let c:=Nat.findGreatest f h
  have m : c≤h := Nat.findGreatest_le _
  have found : f c:=Nat.findGreatest_spec (P:=f) (m:=k) (by omega) ⟨oddK,lo,ring⟩
  obtain ⟨o,l,C,once,inside,edge⟩:=found
  have old : c≠3 := by
    intro eq
    have bad : Has G L 3 := eq ▸ (show Has G L c from ⟨C,once,inside,edge⟩)
    obtain ⟨D,_,h,e⟩:=bad
    exact tri _ (h 0) _ (h 1) _ (h 2) (e 0) (e 1) (e 2)
  refine ⟨c,by omega,m,o,⟨⟨l,C,once,inside,edge,?_⟩⟩⟩
  intro better
  by_cases short : c+2≤h
  · have bigger : c+2≤c:=Nat.le_findGreatest (P:=f) short ⟨by omega,by omega,better⟩
    omega
  exact absent ((show c+2=h+2 by omega) ▸ better)

theorem rim (once : L.Nodup) (minimum : ∀ x∈L,d≤G.degreeIn L x)
    (stock : 2≤d) (size : L.length≤4*d) (tri : TriangleFree G L)
    (odd : ¬∃ part : {v : Fin n // v∈L}→Bool,∀ x y : {v : Fin n // v∈L},
        G.Adj x.val y.val → part x≠part y)
    (absent : ¬Has G L 33) : ∃ c,5≤c ∧ c≤31 ∧ c%2=1 ∧ Nonempty (Rim G L c) := by
  exact rimTo (h:=31) (by decide) (by decide) once minimum stock size tri odd absent

#print axioms rimTo
#print axioms rim
end Erdos556External.OddContactSeed
