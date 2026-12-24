module
import all C40SpliceRanking
import all C40RankedShoreEdges
import all C20SplicedCycle
import all C32SpliceFans
import all Erdos556External.Even47GraphCaps

namespace Erdos556External.C20SpliceClose
open SimpleGraph RamseyC9 Finset ActualCoreComponents C46TruncatedShore
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000

private abbrev Family {n : Nat} (W : Finset (Fin n)) := {x : Fin n // x∈W.toList}

private def lift {n : Nat} (W : Finset (Fin n)) (L : List (Fin n)) (support : ∀ x∈L,x∈W) :
    List (Family W) :=
  L.attach.map fun x=>⟨x.val,mem_toList.mpr (support x.val x.property)⟩

private theorem project {n : Nat} (W : Finset (Fin n)) (L : List (Fin n)) (support : ∀ x∈L,x∈W) :
    (lift W L support).map Subtype.val=L := by
  simp [lift,List.map_map,Function.comp_def]

private theorem lift_len {n : Nat} (W : Finset (Fin n)) (L : List (Fin n)) (support : ∀ x∈L,x∈W) :
    (lift W L support).length=L.length := by simp [lift]

private theorem lift_get {n : Nat} (W : Finset (Fin n)) (L : List (Fin n)) (support : ∀ x∈L,x∈W)
    (i : Nat) (hi : i<(lift W L support).length) :
    (lift W L support)[i].val=L[i]'(by simpa only [lift_len] using hi) := by
  have hL : i<L.length := by simpa only [lift_len] using hi
  have equal := congrArg (fun M : List (Fin n)=>M[i]?) (project W L support)
  simpa only [List.getElem?_map,getElem?_pos (lift W L support) i hi,getElem?_pos L i hL,
    Option.map_some,Option.some.injEq] using equal

theorem cycle {n r k base t budget : Nat} (G : Graph n) {A S B : Finset (Fin n)}
    (T : Truncation A S r) (F : C32SpliceFans.Fans G T.picked B k) (outside : Disjoint (A∪S) B)
    (shape : C20SplicedCycle.Shape A.card r k) (room : 2*k ≤ r)
    (onA : ∀ x∈A,base ≤ G.degreeIn T.carrier.toList x)
    (onT : ∀ i : Fin r,A.card-budget/(t-i.val) ≤ (A.filter (G.Adj (T.take i))).card)
    (interior : 20 ≤ 2*base)
    (ranked : ∀ i : Fin r,20 ≤ max base (A.card-1+i.val)+(A.card-budget/(t-i.val))) :
    ExteriorBlockReduction.ContainsExact G 20 := by
  classical
  let C := F.contacts.toFinset
  let D := F.centres.toFinset
  let W := T.carrier∪D
  let V := Family W
  letI : Fintype V := List.Subtype.fintype W.toList
  let K : SimpleGraph V := (InitialCoreConnectivity.actualGraph G).induce {x : Fin n | x∈W.toList}
  have shrink : T.carrier⊆A∪S := by
    intro x hx
    rcases mem_union.mp hx with hA|hT
    · exact mem_union_left _ hA
    exact mem_union_right _ (T.picked_subset hT)
  have outsideD : D⊆B := fun _ hx=>F.onB _ (List.mem_toFinset.mp hx)
  have disjoint : Disjoint T.carrier D :=
    Finset.disjoint_of_subset_left shrink (Finset.disjoint_of_subset_right outsideD outside)
  have order : Fintype.card V=20 := by
    unfold V Family
    rw [family_order W.toList W.nodup_toList,Finset.length_toList]
    change (T.carrier∪D).card=20
    rw [Finset.card_union_of_disjoint disjoint,T.carrier_card]
    have dCard : D.card=k := (List.toFinset_card_of_nodup F.distinctCentres).trans F.centreCount
    rw [dCard]
    exact C20SplicedCycle.total shape
  let free := T.picked\C
  let SList := F.contacts++free.toList
  have onPicked (x : Fin n) (mem : x∈SList) : x∈T.picked := by
    rcases List.mem_append.mp mem with known|unused
    · exact F.onS _ known
    exact (mem_sdiff.mp (mem_toList.mp unused)).1
  have cSub : C⊆T.picked := fun _ hx=>F.onS _ (List.mem_toFinset.mp hx)
  have cCard : C.card=F.contacts.length := List.toFinset_card_of_nodup F.distinctContacts
  have sCount : SList.length=r := by
    unfold SList
    rw [List.length_append,Finset.length_toList]
    have pay := Finset.card_le_card cSub
    have fCard : free.card=r-C.card := by
      unfold free
      rw [card_sdiff,inter_eq_left.mpr cSub,T.picked_card]
    rw [fCard,←cCard,T.picked_card] at *
    omega
  have sDistinct : SList.Nodup := by
    apply List.nodup_append.mpr
    exact ⟨F.distinctContacts,free.nodup_toList,fun x hx y hy eq=>
      (mem_sdiff.mp (mem_toList.mp hy)).2 (List.mem_toFinset.mpr (eq ▸ hx))⟩
  have aSupport (x : Fin n) (hx : x∈A.toList) : x∈W :=
    mem_union_left _ (mem_union_left _ (mem_toList.mp hx))
  have sSupport (x : Fin n) (hx : x∈SList) : x∈W :=
    mem_union_left _ (mem_union_right _ (onPicked x hx))
  have bSupport (x : Fin n) (hx : x∈F.centres) : x∈W :=
    mem_union_right _ (List.mem_toFinset.mpr hx)
  let aList := lift W A.toList aSupport
  let sList := lift W SList sSupport
  let bList := lift W F.centres bSupport
  have aProject : aList.map Subtype.val=A.toList := project W _ _
  have sProject : sList.map Subtype.val=SList := project W _ _
  have bProject : bList.map Subtype.val=F.centres := project W _ _
  have aCount : aList.length=A.card := (lift_len W _ _).trans A.length_toList
  have sLen : sList.length=r := (lift_len W _ _).trans sCount
  have bCount : bList.length=k := (lift_len W _ _).trans F.centreCount
  have packed : (aList++sList++bList).Nodup := by
    apply List.Nodup.of_map (f:=Subtype.val)
    rw [List.map_append,List.map_append,aProject,sProject,bProject]
    apply List.nodup_append.mpr
    refine ⟨List.nodup_append.mpr ⟨A.nodup_toList,sDistinct,?_⟩,F.distinctCentres,?_⟩
    · intro x hx y hy eq
      exact (Finset.disjoint_left.mp T.apart (mem_toList.mp hx) (eq.symm ▸ T.picked_subset (onPicked y hy)))
    · intro x hx y hy eq
      have hit : x∈T.carrier := by
        rcases List.mem_append.mp hx with aa|ss
        · exact mem_union_left _ (mem_toList.mp aa)
        exact mem_union_right _ (onPicked _ ss)
      exact Finset.disjoint_left.mp disjoint hit (eq.symm ▸ List.mem_toFinset.mpr hy)
  let X := aList.toFinset
  have xMem (v : V) : v∈X ↔ v.val∈A := by
    rw [List.mem_toFinset]
    constructor
    · intro h
      apply mem_toList.mp
      rw [←aProject]
      exact List.mem_map.mpr ⟨v,h,rfl⟩
    intro h
    have hit : v.val∈aList.map Subtype.val := by rw [aProject]; exact mem_toList.mpr h
    obtain ⟨u,mem,same⟩ := List.mem_map.mp hit
    exact Subtype.ext same ▸ mem
  have xCard : X.card=A.card := (List.toFinset_card_of_nodup
    (List.nodup_append.mp (List.nodup_append.mp packed).1).1).trans aCount
  let carry : Fin r ↪ V := ⟨fun i=>⟨T.take i,mem_toList.mpr (mem_union_left _
    (mem_union_right _ (mem_map.mpr ⟨i,mem_univ _,rfl⟩)))⟩,
    fun _ _ eq=>T.take.injective (congrArg Subtype.val eq)⟩
  have carryFresh (i : Fin r) : carry i∉X := fun h=>
    Finset.disjoint_left.mp T.apart ((xMem _).mp h) (T.into i)
  have carryCovers (v : V) (onPick : v.val∈T.picked) : ∃ i, carry i=v := by
    obtain ⟨i,_,same⟩ := mem_map.mp onPick
    exact ⟨i,Subtype.ext same⟩
  have degree (v : V) : K.degree v=G.degreeIn W.toList v.val := by
    rw [←card_neighborSet_eq_degree]
    refine Eq.trans ?_ (family_degree G W.toList W.nodup_toList v)
    exact congrArg (@Fintype.card _) (Subsingleton.elim _ _)
  have enoughA (v : V) (inX : v∈X) : base ≤ K.degree v := by
    have d0 := onA v.val ((xMem _).mp inX)
    rw [degree,C40SpliceRanking.degree_card]
    rw [C40SpliceRanking.degree_card] at d0
    exact d0.trans (card_le_card (Finset.filter_subset_filter _ (fun _ hx=>mem_union_left _ hx)))
  have enoughT (i : Fin r) : A.card-budget/(t-i.val) ≤ K.degree (carry i) := by
    have d0 := onT i
    rw [degree,C40SpliceRanking.degree_card]
    exact d0.trans (card_le_card (Finset.filter_subset_filter _ (fun _ hx=>mem_union_left _ (mem_union_left _ hx))))
  obtain ⟨rim,once,edge⟩ := C20PartialCycleClosure.close K order (by
    intro H le
    have hA (x : V) (hx : x∈X) : base ≤ H.degree x :=
      (enoughA x hx).trans (degree_le_of_le le)
    have hT (i : Fin r) : A.card-budget/(t-i.val) ≤ H.degree (carry i) :=
      (enoughT i).trans (degree_le_of_le le)
    rcases C40RankedShoreEdges.addable H X carry _ carryFresh hA hT interior
      (fun i=>by rw [xCard];exact ranked i) with ⟨clique,cross⟩|next
    · left
      have allowed : C20SplicedCycle.Shape aList.length sList.length bList.length := by
        rwa [aCount,sLen,bCount]
      refine C20SplicedCycle.cycle (shared:=F.shared) H aList sList bList allowed packed ?_ ?_
        (by rwa [bCount,sLen]) (fun hs=>bCount.trans (F.sharedOnly hs)) ?_
      · intro a ha b hb distinct
        exact clique a (List.mem_toFinset.mpr ha) b (List.mem_toFinset.mpr hb) distinct
      · intro a ha b hb
        have hb' : b.val∈SList := by
          rw [←sProject]
          exact List.mem_map.mpr ⟨b,hb,rfl⟩
        obtain ⟨i,rfl⟩ := carryCovers b (onPicked _ hb')
        exact cross a (List.mem_toFinset.mpr ha) i
      intro i
      let j : Fin F.centres.length := ⟨i.val,lt_of_lt_of_eq i.isLt (lift_len W _ _)⟩
      have sizeJ := j.isLt
      have slotFin := C32SpliceFans.slot_lt F.contactCount F.sharedOnly (sizeJ.trans_eq F.centreCount)
      have contactBound : F.contacts.length≤2*k := by have h:=F.contactCount;omega
      have slotAt : C32SpliceFans.slot F.shared i.val+1<F.contacts.length := slotFin
      have enoughS : C32SpliceFans.slot F.shared i.val+1<r := by omega
      have onB : (bList[i.val]).val=F.centres[j.val] := lift_get W _ _ _ i.isLt
      have firstAt : (sList[C32SpliceFans.slot F.shared i.val]'(by rw [sLen]; have := i.isLt; omega)).val=
          (F.contacts[C32SpliceFans.slot F.shared j.val]'((Nat.lt_succ_self _).trans slotFin)) := by
        rw [lift_get]
        exact List.getElem_append_left ((Nat.lt_succ_self _).trans slotAt)
      have lastAt : (sList[C32SpliceFans.slot F.shared i.val+1]'(by rw [sLen]; have := i.isLt; omega)).val=
          (F.contacts[C32SpliceFans.slot F.shared j.val+1]'(slotFin)) := by
        rw [lift_get]
        exact List.getElem_append_left slotAt
      refine ⟨le ?_,le ?_⟩
      · change G.Adj (bList[i.val]).val (sList[C32SpliceFans.slot F.shared i.val]'(by rw [sLen]; have := i.isLt; omega)).val
        rw [onB,firstAt]
        exact (F.paired j).1
      change G.Adj (bList[i.val]).val (sList[C32SpliceFans.slot F.shared i.val+1]'(by rw [sLen]; have := i.isLt; omega)).val
      rw [onB,lastAt]
      exact (F.paired j).2
    exact Or.inr next)
  exact ⟨fun i=>(rim i).val,fun i j same=>once (Subtype.ext same),edge⟩

#print axioms cycle
end Erdos556External.C20SpliceClose
