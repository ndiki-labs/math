module
import all Erdos556External.InitialCoreConnectivity
import all Erdos556External.RoutePathTransport
import all Erdos556External.PathRouting
import all Erdos556External.TwoPathExtension
import all RamseyC9.DegreePeeling
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Private selected weak rooted-path producer, Christian Hissibini.
For the ACTUAL dense block recruited at threshold116. The degree vertex
and two Menger paths are recruited, not supplied. No full Fan theorem.
DRAFT until all kernel/type/axiom/admission gates pass. -/
namespace Erdos556External.RootedThreePaths26
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open InitialCoreConnectivity (actualGraph)
open scoped BigOperators Classical
universe u
set_option autoImplicit false

private theorem outside_pair {n : Nat} (large : 3≤n) (a b : Fin n) :
    ∃ t : Fin n,t≠a ∧ t≠b := by
  classical
  by_contra absent
  have cover : (Finset.univ : Finset (Fin n))⊆{a,b} := by
    intro v _
    by_cases ha:v=a
    · simp [ha]
    by_cases hb:v=b
    · simp [hb]
    exact False.elim (absent ⟨v,ha,hb⟩)
  have bound:=Finset.card_le_card cover
  have pair:=Finset.card_insert_le a ({b} : Finset (Fin n))
  simp only [Finset.card_univ,Fintype.card_fin,Finset.card_singleton] at bound pair
  omega

private theorem native_two_connected {n : Nat} (G : RamseyC9.Graph n)
    (two : G.IsTwoConnected) :
    ∀ S : Set (Fin n),S.ncard<2 → ((actualGraph G).induce Sᶜ).Connected := by
  classical
  intro S small
  have only (v w : Fin n) (hv:v∈S) (hw:w∈S) : v=w := by
    by_contra different
    have subset : ({v,w} : Set (Fin n))⊆S := by
      intro t member
      rcases (show t=v ∨ t=w by simpa using member) with rfl|rfl
      · exact hv
      · exact hw
    have count:=Set.ncard_le_ncard subset
    rw [Set.ncard_pair different] at count
    omega
  have remaining : ∃ v : Fin n,v∉S := by
    by_contra absent
    have equal : S=Set.univ := by
      ext v
      simp only [Set.mem_univ,iff_true]
      by_contra outside
      exact absent ⟨v,outside⟩
    rw [equal,Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin] at small
    have large:=two.1
    omega
  obtain ⟨v,hv⟩:=remaining
  refine {preconnected:=?_,nonempty:=⟨⟨v,hv⟩⟩}
  intro a b
  have deleted : ∃ t : Fin n,a.val≠t ∧ b.val≠t ∧ ∀ z∈S,z=t := by
    by_cases present : S.Nonempty
    · obtain ⟨t,ht⟩:=present
      refine ⟨t,?_,?_,fun z hz=>only z t hz ht⟩
      · intro same
        apply a.property
        rw [same]
        exact ht
      · intro same
        apply b.property
        rw [same]
        exact ht
    · obtain ⟨t,ta,tb⟩:=outside_pair two.1 a.val b.val
      exact ⟨t,Ne.symm ta,Ne.symm tb,fun z hz=>False.elim (present ⟨z,hz⟩)⟩
  obtain ⟨t,awayA,awayB,covered⟩:=deleted
  obtain ⟨length,path,avoids⟩:=two.2 t a.val b.val awayA awayB
  let points : Fin (length+1) → ↥(Sᶜ):=fun i=>⟨path.vertex i,by
    intro member
    exact avoids i (covered _ member)⟩
  have first : points ⟨0,by omega⟩=a:=Subtype.ext path.first
  have firstZero : points 0=a := by
    have index : (0 : Fin (length+1))=⟨0,by omega⟩ := by apply Fin.ext;simp
    rw [index]
    exact first
  have last : points (Fin.last length)=b:=Subtype.ext path.last
  have travel : ∀ i : Fin (length+1),
      ((actualGraph G).induce Sᶜ).Reachable (points 0) (points i) := by
    intro i
    induction i using Fin.induction with
    | zero => exact Reachable.refl _
    | succ i ih =>
      exact ih.trans (show ((actualGraph G).induce Sᶜ).Adj (points i.castSucc) (points i.succ)
        from path.consecutive i).reachable
  simpa only [firstZero,last] using travel (Fin.last length)

private theorem nodup_sum {A : Type} [DecidableEq A] (xs : List A) (nd : xs.Nodup) (f : A → Nat) :
    (xs.map f).sum=xs.toFinset.sum f := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have notin : x∉xs.toFinset:=by simpa only [List.mem_toFinset] using (List.nodup_cons.mp nd).1
    simp only [List.map_cons,List.sum_cons,List.toFinset_cons,Finset.sum_insert notin,ih nd.of_cons]

private theorem middle_vertex {n : Nat} (large : 26≤n) (G : RamseyC9.Graph n)
    (dense : 25*(n-1)<2*G.edgeCount) (x y : Fin n) :
    ∃ z : Fin n,z≠x ∧ z≠y ∧ 4≤G.degreeIn (List.finRange n) z := by
  classical
  let f:=G.degreeIn (List.finRange n)
  have cap (v : Fin n) : f v≤n := by
    have bound : G.degreeIn (List.finRange n) v≤(List.finRange n).length:=List.countP_le_length
    simpa only [List.length_finRange] using bound
  have handshake : (∑ v : Fin n,f v)=2*G.edgeCount := by
    have source:=G.degree_sum (List.finRange n)
    rw [nodup_sum _ (List.nodup_finRange _) f] at source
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

private theorem join_center {V : Type u} {edge : V → V → Prop} {a b : Nat}
    (symm : ∀ x y,edge x y → edge y x)
    (P : Path edge (a+1)) (Q : Path edge (b+1)) (z : V)
    (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (freshP : ∀ i,P.vertex i≠z) (freshQ : ∀ i,Q.vertex i≠z)
    (enter : edge (P.vertex ⟨a,by omega⟩) z)
    (leave : edge z (Q.vertex ⟨b,by omega⟩)) :
    ∃ R : Path edge (a+2+b+1),
      R.vertex ⟨0,by omega⟩=P.vertex ⟨0,by omega⟩ ∧
      R.vertex ⟨a+2+b,by omega⟩=Q.vertex ⟨0,by omega⟩ := by
  let middle : Path edge 3:=Erdos556.IndexedPaths.ofList
    [P.vertex ⟨a,by omega⟩,z,Q.vertex ⟨b,by omega⟩]
    ⟨by simp [List.nodup_cons,freshP,apart,Ne.symm (freshQ ⟨b,by omega⟩)],.cons enter (.cons leave (.single _))⟩ rfl
  have shared : P.vertex ⟨a,by omega⟩=middle.vertex ⟨0,by omega⟩:=rfl
  have meet : ∀ i j,P.vertex i=middle.vertex j → i.val=a ∧ j.val=0 := by
    intro i j same
    fin_cases j
    · change P.vertex i=P.vertex ⟨a,by omega⟩ at same
      exact ⟨congrArg Fin.val (P.injective same),rfl⟩
    · change P.vertex i=z at same
      exact False.elim (freshP i same)
    · change P.vertex i=Q.vertex ⟨b,by omega⟩ at same
      exact False.elim (apart i _ same)
  let J:=PathRouting.join P middle shared meet
  let U:=reversed symm Q
  have lastJ : J.vertex ⟨a+2,by omega⟩=Q.vertex ⟨b,by omega⟩:=PathRouting.join_last P middle shared meet
  have firstU : U.vertex ⟨0,by omega⟩=Q.vertex ⟨b,by omega⟩ := by
    change Q.vertex ⟨b-0,by omega⟩=Q.vertex ⟨b,by omega⟩
    simp only [Nat.sub_zero]
  have sharedLast : J.vertex ⟨a+2,by omega⟩=U.vertex ⟨0,by omega⟩:=lastJ.trans firstU.symm
  have meetLast : ∀ i j,J.vertex i=U.vertex j → i.val=a+2 ∧ j.val=0 := by
    intro i j same
    have uq : U.vertex j=Q.vertex ⟨b-j.val,by have:=j.isLt;omega⟩:=rfl
    rcases PathRouting.join_support P middle shared meet i with ⟨t,support⟩|⟨t,support⟩
    · exact False.elim (apart t _ (support.symm.trans (same.trans uq)))
    · have actual : middle.vertex t=Q.vertex ⟨b-j.val,by have:=j.isLt;omega⟩:=support.symm.trans (same.trans uq)
      fin_cases t
      · change P.vertex ⟨a,by omega⟩=Q.vertex ⟨b-j.val,by have:=j.isLt;omega⟩ at actual
        exact False.elim (apart _ _ actual)
      · change z=Q.vertex ⟨b-j.val,by have:=j.isLt;omega⟩ at actual
        exact False.elim (freshQ _ actual.symm)
      · have anchored : J.vertex i=Q.vertex ⟨b,by omega⟩:=support
        have left:=congrArg Fin.val (J.injective (anchored.trans lastJ.symm))
        have right:=congrArg Fin.val (U.injective (same.symm.trans (anchored.trans firstU.symm)))
        exact ⟨left,right⟩
  let R:=PathRouting.join J U sharedLast meetLast
  refine ⟨R,(PathRouting.join_first J U sharedLast meetLast).trans
    (PathRouting.join_first P middle shared meet),?_⟩
  have back : U.vertex ⟨b,by omega⟩=Q.vertex ⟨0,by omega⟩ := by
    change Q.vertex ⟨b-b,by omega⟩=Q.vertex ⟨0,by omega⟩
    simp only [Nat.sub_self]
  exact (PathRouting.join_last J U sharedLast meetLast).trans back

private theorem prefix_before_center {V : Type u} {edge : V → V → Prop} {a : Nat}
    (P : Path edge (a+1)) (z : V) (notFirst : P.vertex ⟨0,by omega⟩≠z)
    (occurs : ∃ t,P.vertex t=z) :
    ∃ r : Nat,∃ R : Path edge (r+1),
      R.vertex ⟨0,by omega⟩=P.vertex ⟨0,by omega⟩ ∧
      (∀ i,∃ j,R.vertex i=P.vertex j) ∧ (∀ i,R.vertex i≠z) ∧
      edge (R.vertex ⟨r,by omega⟩) z := by
  obtain ⟨t,located⟩:=occurs
  have positive : 1≤t.val := by
    by_contra small
    have same : t=(⟨0,by omega⟩ : Fin (a+1)):=Fin.ext (by change t.val=0;omega)
    exact notFirst (same ▸ located)
  let r:=t.val-1
  let R : Path edge (r+1):={
    vertex:=fun i=>P.vertex ⟨i.val,by have:=i.isLt;have:=t.isLt;dsimp only [r] at *;omega⟩
    injective:=by intro i j same;exact Fin.ext (congrArg (fun k : Fin (a+1)=>k.val) (P.injective same))
    step:=by
      intro i
      exact P.step ⟨i.val,by have:=i.isLt;have:=t.isLt;dsimp only [r] at *;omega⟩ }
  refine ⟨r,R,rfl,?_,?_,?_⟩
  · intro i
    exact ⟨_,rfl⟩
  · intro i same
    have indices:=congrArg Fin.val (P.injective (same.trans located.symm))
    change i.val=t.val at indices
    have:=i.isLt
    dsimp only [r] at *
    omega
  · have raw:=P.step ⟨r,by have:=t.isLt;dsimp only [r];omega⟩
    have next : (⟨r+1,by have:=t.isLt;dsimp only [r];omega⟩ : Fin (a+1))=t:=Fin.ext (by dsimp only [r];omega)
    change edge (R.vertex ⟨r,by omega⟩) (P.vertex ⟨r+1,by have:=t.isLt;dsimp only [r];omega⟩) at raw
    rwa [next,located] at raw

private theorem native_degree {n : Nat} (G : RamseyC9.Graph n) (v : Fin n) :
    degree (actualGraph G).Adj v=G.degreeIn (List.finRange n) v := by
  classical
  have first:=Fintype.card_of_subtype (p:=fun w=>G.Adj v w)
    ((List.finRange n).toFinset.filter (fun w=>G.Adj v w)) (by intro w;simp)
  have second : ((List.finRange n).toFinset.filter (fun w=>G.Adj v w)).card=G.degreeIn (List.finRange n) v:=
    (List.nodup_finRange _).card_eq_countP
  exact first.trans second

private theorem from_routes {V : Type u} {edge : V → V → Prop} {a b : Nat}
    (symm : ∀ x y,edge x y → edge y x)
    (P : Path edge (a+1)) (Q : Path edge (b+1)) (z : V)
    (positiveP : 1≤a) (positiveQ : 1≤b)
    (firstP : P.vertex ⟨0,by omega⟩≠z) (firstQ : Q.vertex ⟨0,by omega⟩≠z)
    (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (zp : edge z (P.vertex ⟨a,by omega⟩)) (zq : edge z (Q.vertex ⟨b,by omega⟩)) :
    ∃ q : Nat,3≤q ∧ ∃ R : Path edge (q+1),
      R.vertex ⟨0,by omega⟩=P.vertex ⟨0,by omega⟩ ∧
      R.vertex ⟨q,by omega⟩=Q.vertex ⟨0,by omega⟩ := by
  by_cases onP : ∃ i,P.vertex i=z
  · obtain ⟨r,T,first,support,fresh,enter⟩:=prefix_before_center P z firstP onP
    have freshQ : ∀ i,Q.vertex i≠z := by
      obtain ⟨t,atCenter⟩:=onP
      intro i same
      exact apart t i (atCenter.trans same.symm)
    have disjoint : ∀ i j,T.vertex i≠Q.vertex j := by
      intro i j same
      obtain ⟨t,onOriginal⟩:=support i
      exact apart t j (onOriginal.symm.trans same)
    obtain ⟨R,begin,finish⟩:=join_center symm T Q z disjoint fresh freshQ enter zq
    exact ⟨r+2+b,by omega,R,begin.trans first,finish⟩
  · have freshP : ∀ i,P.vertex i≠z:=fun i same=>onP ⟨i,same⟩
    by_cases onQ : ∃ i,Q.vertex i=z
    · obtain ⟨r,T,first,support,fresh,enter⟩:=prefix_before_center Q z firstQ onQ
      have disjoint : ∀ i j,T.vertex i≠P.vertex j := by
        intro i j same
        obtain ⟨t,onOriginal⟩:=support i
        exact apart j t (same.symm.trans onOriginal)
      obtain ⟨R,begin,finish⟩:=join_center symm T P z disjoint fresh freshP enter zp
      let U:=reversed symm R
      have uf : U.vertex ⟨0,by omega⟩=P.vertex ⟨0,by omega⟩ := by
        change R.vertex ⟨r+2+a-0,by omega⟩=P.vertex ⟨0,by omega⟩
        simpa only [Nat.sub_zero] using finish
      have ul : U.vertex ⟨r+2+a,by omega⟩=Q.vertex ⟨0,by omega⟩ := by
        change R.vertex ⟨r+2+a-(r+2+a),by omega⟩=Q.vertex ⟨0,by omega⟩
        simpa only [Nat.sub_self] using begin.trans first
      exact ⟨r+2+a,by omega,U,uf,ul⟩
    · have freshQ : ∀ i,Q.vertex i≠z:=fun i same=>onQ ⟨i,same⟩
      obtain ⟨R,first,last⟩:=join_center symm P Q z apart freshP freshQ (symm _ _ zp) zq
      exact ⟨a+2+b,by omega,R,first,last⟩

theorem rooted_in_dense_block {n : Nat} (large : 26≤n) (G : RamseyC9.Graph n)
    (two : G.IsTwoConnected) (dense : 25*(n-1)<2*G.edgeCount)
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
    RoutePathTransport.recruit_indexed H 2 (native_two_connected G two) A B sizeA sizeB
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
  obtain ⟨q,long,R,first,last⟩:=from_routes (fun _ _ e=>G.symmetric e) (paths i) (paths j) z
    (positive i) (positive j) (by rw [firstI];exact Ne.symm zx)
    (by rw [firstJ];exact Ne.symm zy) (disjoint i j ij) zi zj
  exact ⟨q,long,R,first.trans firstI,last.trans firstJ⟩

#check rooted_in_dense_block
#print axioms rooted_in_dense_block
end Erdos556External.RootedThreePaths26
