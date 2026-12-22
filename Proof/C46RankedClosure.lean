module
import all Erdos556External.HamiltonConnectedClosure

namespace Erdos556External.C46RankedClosure
open SimpleGraph Finset
open scoped Classical
set_option autoImplicit false
universe u

theorem addable {V : Type u} [Fintype V] (H : SimpleGraph V)
    (A : Finset V) {r base target : Nat} (T : Fin r ↪ V) (floor : Fin r → Nat)
    (apart : ∀ i,T i∉A) (cover : ∀ x : V,x∈A ∨ ∃ i,T i=x)
    (onA : ∀ x∈A,base≤H.degree x) (onT : ∀ i,floor i≤H.degree (T i))
    (interior : target≤2*base) (outer : target≤2*A.card)
    (cross : ∀ i,target≤max base (A.card-1+i.val)+floor i)
    (incomplete : ¬ ∀ x y : V,x≠y → H.Adj x y) :
    ∃ x y : V,x≠y ∧ ¬H.Adj x y ∧ target≤H.degree x+H.degree y := by
  classical
  by_cases someA : ∃ x∈A,∃ y∈A,x≠y ∧ ¬H.Adj x y
  · obtain ⟨x,hx,y,hy,ne,missing⟩ := someA
    refine ⟨x,y,ne,missing,?_⟩
    have xFloor := onA x hx
    have yFloor := onA y hy
    omega
  have clique (x y : V) (hx : x∈A) (hy : y∈A) (ne : x≠y) : H.Adj x y := by
    by_contra absent
    exact someA ⟨x,hx,y,hy,ne,absent⟩
  let bad (i : Nat) : Prop := ∃ hi : i<r,∃ x∈A,¬H.Adj x (T ⟨i,hi⟩)
  by_cases someT : ∃ i,bad i
  · let i := Nat.find someT
    obtain ⟨room,x,onX,missing⟩ : bad i := Nat.find_spec someT
    let tag : Fin r := ⟨i,room⟩
    have previous (j : Fin i) : H.Adj x (T ⟨j.val,by have h:=j.isLt;omega⟩) := by
      by_contra absent
      have pay := Nat.find_min' someT (show bad j.val from ⟨_,x,onX,absent⟩)
      exact (Nat.not_le_of_lt j.isLt) pay
    let B : Finset V := A.erase x
    let map : Fin i ↪ V := ⟨fun j=>T ⟨j.val,by have h:=j.isLt;omega⟩,
      fun j k eq=>Fin.ext (congrArg (fun t : Fin r=>t.val) (T.injective eq))⟩
    let C : Finset V := (Finset.univ : Finset (Fin i)).map map
    have separate : Disjoint B C := by
      apply Finset.disjoint_left.mpr
      intro y hB hC
      obtain ⟨j,_,eq⟩ := mem_map.mp hC
      exact apart ⟨j.val,by have h:=j.isLt;omega⟩ (eq.symm ▸ (mem_erase.mp hB).2)
    have neighbors : B∪C⊆H.neighborFinset x := by
      intro y hy
      rw [mem_neighborFinset]
      rcases mem_union.mp hy with old|added
      · have ⟨neq,inA⟩ := mem_erase.mp old
        exact clique x y onX inA neq.symm
      obtain ⟨j,_,rfl⟩ := mem_map.mp added
      exact previous j
    have counted := card_le_card neighbors
    rw [card_union_of_disjoint separate,card_neighborFinset_eq_degree] at counted
    have cardB : B.card=A.card-1 := card_erase_of_mem onX
    have cardC : C.card=i := by simp [C]
    rw [cardB,cardC] at counted
    have xBound := Nat.max_le.mpr ⟨onA x onX,counted⟩
    have yBound := onT tag
    have paid := cross tag
    exact ⟨x,T tag,fun eq=>apart tag (eq ▸ onX),missing,
      paid.trans (Nat.add_le_add xBound yBound)⟩
  have all (x : V) (hx : x∈A) (i : Fin r) : H.Adj x (T i) := by
    by_contra absent
    exact someT ⟨i.val,i.isLt,x,hx,absent⟩
  have degreeT (i : Fin r) : A.card≤H.degree (T i) := by
    rw [←card_neighborFinset_eq_degree]
    exact card_le_card (fun x hx=>by rw [mem_neighborFinset];exact (all x hx i).symm)
  push Not at incomplete
  obtain ⟨x,y,ne,absent⟩ := incomplete
  have exterior (x y : V) (ne : x≠y) (ab : ¬H.Adj x y) : ∃ i,T i=x := by
    rcases cover x with hx|other
    · rcases cover y with hy|⟨i,rfl⟩
      · exact (ab (clique x y hx hy ne)).elim
      exact (ab (all x hx i)).elim
    exact other
  obtain ⟨i,rfl⟩ := exterior x y ne absent
  obtain ⟨j,rfl⟩ := exterior y (T i) ne.symm (fun edge=>absent edge.symm)
  refine ⟨T i,T j,ne,absent,?_⟩
  have first := degreeT i
  have last := degreeT j
  omega

#print axioms addable
end Erdos556External.C46RankedClosure
