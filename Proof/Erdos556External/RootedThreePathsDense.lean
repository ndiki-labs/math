module
public meta import Lean.PrivateName
import all Erdos556External.RootedThreePaths26

/-! Christian Hissibini, private candidate. The weaker density margin
already supplies a third vertex of degree four. Reuse the same exact
Menger and path joins at the prescribed ends. -/
namespace Erdos556External.RootedThreePathsDense

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open InitialCoreConnectivity (actualGraph)
open scoped BigOperators Classical
set_option autoImplicit false

macro "rootedFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.RootedThreePaths26 name.getId))

private theorem middle_vertex {n : Nat} (large : 7≤n) (G : RamseyC9.Graph n)
    (dense : 6*(n-1)<2*G.edgeCount) (x y : Fin n) :
    ∃ z : Fin n,z≠x ∧ z≠y ∧ 4≤G.degreeIn (List.finRange n) z := by
  classical
  let f:=G.degreeIn (List.finRange n)
  have cap (v : Fin n) : f v≤n := by
    have bound : G.degreeIn (List.finRange n) v≤(List.finRange n).length:=List.countP_le_length
    simpa only [List.length_finRange] using bound
  have handshake : (∑ v : Fin n,f v)=2*G.edgeCount := by
    have source:=G.degree_sum (List.finRange n)
    rw [(rootedFact% Erdos556External.RootedThreePaths26.nodup_sum) _ (List.nodup_finRange _) f] at source
    have full : (List.finRange n).toFinset=Finset.univ:=by ext v;simp
    simpa only [full,G.edgeCountIn_finRange] using source
  by_contra absent
  have small (v : Fin n) (vx:v≠x) (vy:v≠y) : f v≤3 := by
    by_contra big
    have enough : 4≤G.degreeIn (List.finRange n) v := by change 4≤f v;omega
    exact absent ⟨v,vx,vy,enough⟩
  have each (v : Fin n) : f v≤3+(if v=x then n else 0)+(if v=y then n else 0) := by
    by_cases vx:v=x <;> by_cases vy:v=y
    · simp only [if_pos vx,if_pos vy];have:=cap v;omega
    · simp only [if_pos vx,if_neg vy];have:=cap v;omega
    · simp only [if_neg vx,if_pos vy];have:=cap v;omega
    · simp only [if_neg vx,if_neg vy];have:=small v vx vy;omega
  have total:=Finset.sum_le_sum (fun v (_ : v∈(Finset.univ : Finset (Fin n)))=>each v)
  simp only [Finset.sum_add_distrib] at total
  simp at total
  rw [handshake] at total
  omega

theorem rooted_in_dense_block {n : Nat} (large : 7≤n) (G : RamseyC9.Graph n)
    (two : G.IsTwoConnected) (dense : 6*(n-1)<2*G.edgeCount)
    (x y : Fin n) (different : x≠y) :
    ∃ q : Nat,3≤q ∧ ∃ P : Path G.Adj (q+1),
      P.vertex ⟨0,by omega⟩=x ∧ P.vertex ⟨q,by omega⟩=y := by
  classical
  obtain ⟨z,zx,zy,many⟩:=middle_vertex large G dense x y
  let H:=actualGraph G
  let A : Finset (Fin n):={x,y}
  let N : Finset (Fin n):=Finset.univ.filter (fun v=>G.Adj z v)
  let B:= (N.erase x).erase y
  have sizeN : N.card=G.degreeIn (List.finRange n) z := by
    have full : (List.finRange n).toFinset=Finset.univ:=by ext v;simp
    simpa only [full,N,RamseyC9.Graph.degreeIn] using
      (List.nodup_finRange n).card_eq_countP (P:=fun v=>G.Adj z v)
  have covers : N⊆insert x (insert y B) := by
    intro v member
    by_cases vx:v=x
    · simp [vx]
    by_cases vy:v=y
    · simp [vy]
    · simp [B,vx,vy,member]
  have count:=Finset.card_le_card covers
  have insert1:=Finset.card_insert_le x (insert y B)
  have insert2:=Finset.card_insert_le y B
  have sizeB : 2≤B.card:=by omega
  have sizeA : 2≤A.card:=by simp only [A,Finset.card_pair different,Nat.le_refl]
  obtain ⟨a,b,injectA,injectB,length,paths,valid,disjoint⟩:=
    RoutePathTransport.recruit_indexed H 2 ((rootedFact% Erdos556External.RootedThreePaths26.native_two_connected) G two) A B sizeA sizeB
  have aChoice (r : Fin 2) : a r=x ∨ a r=y := by simpa only [A,Finset.mem_insert,Finset.mem_singleton] using (valid r).1
  have bFacts (r : Fin 2) : b r≠x ∧ b r≠y ∧ G.Adj z (b r) := by
    have first:=Finset.mem_erase.mp (valid r).2.1
    have second:=Finset.mem_erase.mp first.2
    exact ⟨second.1,first.1,(Finset.mem_filter.mp second.2).2⟩
  have positive (r : Fin 2) : 1≤length r := by
    by_contra small
    have same : (⟨0,by omega⟩ : Fin (length r+1))=⟨length r,by omega⟩:=Fin.ext (by omega)
    have equal : a r=b r:=(valid r).2.2.1.symm.trans ((congrArg (paths r).vertex same).trans (valid r).2.2.2.1)
    rcases aChoice r with first|last
    · exact (bFacts r).1 (equal.symm.trans first)
    · exact (bFacts r).2.1 (equal.symm.trans last)
  have ordered : ∃ i j : Fin 2,i≠j ∧ a i=x ∧ a j=y := by
    rcases aChoice 0 with first|last
    · refine ⟨0,1,by decide,first,?_⟩
      rcases aChoice 1 with wrong|right
      · have equal : (0 : Fin 2)=1:=injectA (first.trans wrong.symm)
        exact False.elim (by simpa using equal)
      · exact right
    · refine ⟨1,0,by decide,?_,last⟩
      rcases aChoice 1 with right|wrong
      · exact right
      · have equal : (0 : Fin 2)=1:=injectA (last.trans wrong.symm)
        exact False.elim (by simpa using equal)
  obtain ⟨i,j,ij,ix,jy⟩:=ordered
  have firstI : (paths i).vertex ⟨0,by omega⟩=x:=(valid i).2.2.1.trans ix
  have firstJ : (paths j).vertex ⟨0,by omega⟩=y:=(valid j).2.2.1.trans jy
  have zi : H.Adj z ((paths i).vertex ⟨length i,by omega⟩) := by
    rw [(valid i).2.2.2.1]
    exact (bFacts i).2.2
  have zj : H.Adj z ((paths j).vertex ⟨length j,by omega⟩) := by
    rw [(valid j).2.2.2.1]
    exact (bFacts j).2.2
  obtain ⟨q,long,R,first,last⟩:=(rootedFact% Erdos556External.RootedThreePaths26.from_routes) (fun _ _ e=>G.symmetric e) (paths i) (paths j) z
    (positive i) (positive j) (by rw [firstI];exact Ne.symm zx)
    (by rw [firstJ];exact Ne.symm zy) (disjoint i j ij) zi zj
  exact ⟨q,long,R,first.trans firstI,last.trans firstJ⟩

#print axioms rooted_in_dense_block

end Erdos556External.RootedThreePathsDense
