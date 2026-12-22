module
import all C10Terminal
import all Erdos556External.RootedThreePathsDense

namespace Erdos556External.C10Safe
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension C10Terminal
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u

theorem rooted {V : Type u} [Fintype V] (H : SimpleGraph V) (A0 : Finset V)
    (many : 4≤A0.card)
    (closed : ∃ c : V,∀ x∈A0,x≠c→∀ y,H.Adj x y→y∈A0)
    (network : ∀ S : Set ↥A0,S.ncard<2→ ((H.induce (A0 : Set V)).induce Sᶜ).Connected)
    (minimum : ∀ v,3≤degree H.Adj v)
    (x y : ↥A0) (different : x≠y) :
    ∃ q : Nat,3≤q ∧ ∃ P : Path (H.induce (A0 : Set V)).Adj (q+1),
      P.vertex ⟨0,by omega⟩=x ∧ P.vertex ⟨q,by omega⟩=y := by
  classical
  obtain ⟨c,stays⟩ := closed
  let K := H.induce (A0 : Set V)
  let A : Finset ↥A0 := {x,y}
  obtain ⟨z',hz,off⟩ := avoid A0 {x.val,y.val,c} (by
    have h := Finset.card_insert_le x.val ({y.val,c} : Finset V)
    have g := Finset.card_insert_le y.val ({c} : Finset V)
    rw [Finset.card_singleton] at g
    omega)
  simp at off
  let z : ↥A0 := ⟨z',hz⟩
  have zx : z≠x := fun e=>off.1 (congrArg Subtype.val e)
  have zy : z≠y := fun e=>off.2.1 (congrArg Subtype.val e)
  let N := (Finset.univ : Finset V).filter (fun v=>H.Adj z' v)
  have sizeN : N.card=degree H.Adj z' := by
    symm
    exact Fintype.card_of_subtype N (by intro t;simp [N])
  obtain ⟨v',seen,different'⟩ := avoid N {x.val,y.val} (by
    have h := Finset.card_insert_le x.val ({y.val} : Finset V)
    rw [Finset.card_singleton] at h
    have d := minimum z'
    omega)
  have edge := (Finset.mem_filter.mp seen).2
  let v : ↥A0 := ⟨v',stays _ hz off.2.2 _ edge⟩
  simp at different'
  have vx : v≠x := fun e=>different'.1 (congrArg Subtype.val e)
  have vy : v≠y := fun e=>different'.2 (congrArg Subtype.val e)
  have link : K.Adj z v := edge
  have zv : z≠v := K.ne_of_adj link
  let B : Finset ↥A0 := {z,v}
  have sizeB : 2≤B.card := by simp only [B,Finset.card_pair zv,Nat.le_refl]
  have sizeA : 2≤A.card:=by simp only [A,Finset.card_pair different,Nat.le_refl]
  obtain ⟨a,b,injectA,injectB,length,paths,valid,disjoint⟩:=
    RoutePathTransport.recruit_indexed K 2 network A B sizeA sizeB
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
  have lastEdge : K.Adj (b i) (b j) := by
    rcases bPair i with hi|hi <;> rcases bPair j with hj|hj
    · exact (diff (hi.trans hj.symm)).elim
    · rw [hi,hj];exact link
    · rw [hi,hj];exact link.symm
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
  have jump : K.Adj (b i) ((paths j).vertex ⟨length j,by omega⟩) := by
    rw [endJ]
    exact lastEdge
  obtain ⟨R,begin,finish⟩ :=
    (rootedFact% Erdos556External.RootedThreePaths26.join_center) (fun _ _ e=>e.symm)
      T (paths j) (b i) separate fresh freshJ enter jump
  have pos:=positive j
  exact ⟨r+2+length j,by omega,R,begin.trans (first.trans firstI),finish.trans firstJ⟩

#print axioms rooted
end Erdos556External.C10Safe
