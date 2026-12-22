module
import all Erdos556External.RootedThreePathsDense

/-! For any two roots, density greater than 2(n−1) supplies an edge
disjoint from the roots. Link to its two ends and keep the edge. -/
namespace Erdos556External.C12RootedFour

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open InitialCoreConnectivity (actualGraph)
open scoped BigOperators Classical
set_option autoImplicit false

private theorem middle_vertex {n : Nat} (large : 5≤n) (G : RamseyC9.Graph n)
    (dense : 4*(n-1)<2*G.edgeCount) (x y : Fin n) :
    ∃ z : Fin n,z≠x ∧ z≠y ∧ 3≤G.degreeIn (List.finRange n) z := by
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
  have small (v : Fin n) (vx:v≠x) (vy:v≠y) : f v≤2 := by
    by_contra big
    have enough : 3≤G.degreeIn (List.finRange n) v := by change 3≤f v;omega
    exact absent ⟨v,vx,vy,enough⟩
  have each (v : Fin n) : f v≤2+(if v=x then n-2 else 0)+(if v=y then n-2 else 0) := by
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

theorem rooted_in_dense_block {n : Nat} (large : 5≤n) (G : RamseyC9.Graph n)
    (two : G.IsTwoConnected) (dense : 4*(n-1)<2*G.edgeCount)
    (x y : Fin n) (different : x≠y) :
    ∃ q : Nat,3≤q ∧ ∃ P : Path G.Adj (q+1),
      P.vertex ⟨0,by omega⟩=x ∧ P.vertex ⟨q,by omega⟩=y := by
  classical
  obtain ⟨z,zx,zy,many⟩:=middle_vertex large G dense x y
  let H:=actualGraph G
  let A : Finset (Fin n):={x,y}
  let N : Finset (Fin n):=Finset.univ.filter (fun v=>G.Adj z v)
  let C:= (N.erase x).erase y
  have sizeN : N.card=G.degreeIn (List.finRange n) z := by
    have full : (List.finRange n).toFinset=Finset.univ:=by ext v;simp
    simpa only [full,N,RamseyC9.Graph.degreeIn] using
      (List.nodup_finRange n).card_eq_countP (P:=fun v=>G.Adj z v)
  have covers : N⊆insert x (insert y C) := by
    intro v member
    by_cases vx:v=x
    · simp [vx]
    by_cases vy:v=y
    · simp [vy]
    · simp [C,vx,vy,member]
  have count:=Finset.card_le_card covers
  have insert1:=Finset.card_insert_le x (insert y C)
  have insert2:=Finset.card_insert_le y C
  have sizeC : 1≤C.card:=by omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp sizeC
  have vy := (Finset.mem_erase.mp hv).1
  have vx := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
  have link : G.Adj z v := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2).2
  have zv : z≠v := H.ne_of_adj link
  let B : Finset (Fin n) := {z,v}
  have sizeB : 2≤B.card := by simp only [B,Finset.card_pair zv,Nat.le_refl]
  have sizeA : 2≤A.card:=by simp only [A,Finset.card_pair different,Nat.le_refl]
  obtain ⟨a,b,injectA,injectB,length,paths,valid,disjoint⟩:=
    RoutePathTransport.recruit_indexed H 2 ((rootedFact% Erdos556External.RootedThreePaths26.native_two_connected) G two) A B sizeA sizeB
  have aChoice (r : Fin 2) : a r=x ∨ a r=y := by simpa only [A,Finset.mem_insert,Finset.mem_singleton] using (valid r).1
  have bPair (r : Fin 2) : b r=z ∨ b r=v := by
    simpa only [B,Finset.mem_insert,Finset.mem_singleton] using (valid r).2.1
  have bFacts (r : Fin 2) : b r≠x ∧ b r≠y := by
    rcases bPair r with first|last
    · rw [first];exact ⟨zx,zy⟩
    rw [last];exact ⟨vx,vy⟩
  have positive (r : Fin 2) : 1≤length r := by
    by_contra small
    have same : (⟨0,by omega⟩ : Fin (length r+1))=⟨length r,by omega⟩:=Fin.ext (by omega)
    have equal : a r=b r:=(valid r).2.2.1.symm.trans ((congrArg (paths r).vertex same).trans (valid r).2.2.2.1)
    rcases aChoice r with first|last
    · exact (bFacts r).1 (equal.symm.trans first)
    · exact (bFacts r).2 (equal.symm.trans last)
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
  have diff : b i≠b j := fun h=>ij (injectB h)
  have lastEdge : G.Adj (b i) (b j) := by
    rcases bPair i with hi|hi <;> rcases bPair j with hj|hj
    · exact (diff (hi.trans hj.symm)).elim
    · rw [hi,hj];exact link
    · rw [hi,hj];exact G.symmetric link
    exact (diff (hi.trans hj.symm)).elim
  have endI := (valid i).2.2.2.1
  have endJ := (valid j).2.2.2.1
  have firstNot : (paths i).vertex ⟨0,by omega⟩≠b i := by
    rw [firstI]
    exact Ne.symm (bFacts i).1
  obtain ⟨r,T,first,support,fresh,enter⟩ :=
    (rootedFact% Erdos556External.RootedThreePaths26.prefix_before_center) (paths i) (b i)
      firstNot ⟨_,endI⟩
  have freshJ (t) : (paths j).vertex t≠b i := fun h=>
    disjoint i j ij _ _ (endI.trans h.symm)
  have separate (a b) : T.vertex a≠(paths j).vertex b := by
    intro same
    obtain ⟨c,orig⟩:=support a
    exact disjoint i j ij c b (orig.symm.trans same)
  have jump : H.Adj (b i) ((paths j).vertex ⟨length j,by omega⟩) := by
    rw [endJ]
    exact lastEdge
  obtain ⟨R,begin,finish⟩ :=
    (rootedFact% Erdos556External.RootedThreePaths26.join_center) (fun _ _ e=>e.symm)
      T (paths j) (b i) separate fresh freshJ enter jump
  have pos:=positive j
  exact ⟨r+2+length j,by omega,R,begin.trans (first.trans firstI),finish.trans firstJ⟩

#print axioms rooted_in_dense_block
end Erdos556External.C12RootedFour
