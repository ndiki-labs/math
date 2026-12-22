module
public meta import Lean.PrivateName
import all C39P36Contacts
import all C28SecondEar
import all C30BlockSupport

namespace Erdos556External.C39SecondEar36
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
universe u

macro "c39ExistingBlock%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C30BlockSupport name.getId))

private theorem exterior_degree {V : Type u} [Fintype V] (G : SimpleGraph V)
    (P : Path G.Adj (36+1)) (minimum : ∀ v,25≤degree G.Adj v)
    (absent : ¬Extends P) (v : Outside P) :
    6≤degree (GraphPathComponents.outsideGraph G P).Adj v := by
  have split := degree_split P v.val
  have sparse := BicycleLengthBound.contacts_sparse G P absent v.val v.property
  have old := minimum v.val
  change 6≤outsideContacts P v.val
  omega

theorem enlarge {V : Type u} [Fintype V] (G : SimpleGraph V) (P : Path G.Adj (36+1))
    (B core : Finset (Outside P)) (sub : core⊆B) (size : B.card=16) (coreSize : 15≤core.card)
    (safe : C30EarAugment.SafeSupport (GraphPathComponents.outsideGraph G P) B)
    (high : ∀ x∈core,15≤outsideContacts P x.val)
    (minimum : ∀ v,25≤degree G.Adj v) (order : Fintype.card V≤94)
    (network : ∀ D : Set V,D.ncard<17 → (G.induce Dᶜ).Connected)
    (absent : ¬Extends P) :
    ∃ S : Finset (Outside P),B⊆S ∧ 17≤S.card ∧
      C30EarAugment.SafeSupport (GraphPathComponents.outsideGraph G P) S := by
  classical
  let H := GraphPathComponents.outsideGraph G P
  let attached (x : Outside P) : Prop := ∃ y,y∉B ∧ H.Adj x y
  let ports := B.filter attached
  have portsSub : ports⊆B := Finset.filter_subset _ _
  have outsideSize : Fintype.card (Outside P)≤57 := by
    have split := card_outside P
    omega
  have inside : ∀ v,6≤degree H.Adj v := exterior_degree G P minimum absent
  by_cases ample : 7≤ports.card
  · have budget : Fintype.card (Outside P)<B.card+ports.card*6 := by omega
    obtain ⟨a,aB,b,bB,ab,E,ear⟩ := C28EarCounting.exists_from_subset H B ports portsSub
      inside (fun x hx=>(Finset.mem_filter.mp hx).2) budget
    obtain ⟨S,inc,more,ready⟩ := C28EarAugment.adjoin H B safe aB bB ab E ear
    exact ⟨S,inc,by omega,ready⟩
  let closed := core \ ports
  have three : 3≤closed.card := by
    have count := Finset.card_sdiff_add_card_inter core ports
    have subCard : (core∩ports).card≤ports.card := Finset.card_le_card Finset.inter_subset_right
    change 3≤(core\ports).card
    omega
  obtain ⟨select⟩ : Nonempty (Fin 3 ↪ ↥closed) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin,Fintype.card_coe] using three)
  let chosen (i : Fin 3) : Outside P := (select i).val
  have picked (i : Fin 3) : chosen i∈core := (Finset.mem_sdiff.mp (select i).property).1
  have onB (i : Fin 3) : chosen i∈B := sub (picked i)
  have noPort (i : Fin 3) : chosen i∉ports := (Finset.mem_sdiff.mp (select i).property).2
  have distinct : Function.Injective chosen := fun i j eq=>select.injective (Subtype.ext eq)
  have trapped (x : Outside P) (inB : x∈B) (off : x∉ports) (y : Outside P) (edge : H.Adj x y) :
      y∈B := by
    by_contra away
    exact off (Finset.mem_filter.mpr ⟨inB,⟨y,away,edge⟩⟩)
  let neighbors (i : Fin 3) : Finset (Outside P) := Finset.univ.filter (H.Adj (chosen i))
  have sizeN (i : Fin 3) : (neighbors i).card=outsideContacts P (chosen i).val := by
    change (neighbors i).card=Fintype.card {y : Outside P // H.Adj (chosen i) y}
    exact (Fintype.card_of_subtype (neighbors i) (fun _=>by simp [neighbors])).symm
  have full (i : Fin 3) : neighbors i=B.erase (chosen i) := by
    have allowed : neighbors i⊆B.erase (chosen i) := by
      intro y mem
      have edge := (Finset.mem_filter.mp mem).2
      exact Finset.mem_erase.mpr ⟨edge.ne',trapped _ (onB i) (noPort i) y edge⟩
    apply Finset.eq_of_subset_of_card_le allowed
    rw [Finset.card_erase_of_mem (onB i),size,sizeN]
    exact high _ (picked i)
  have universal (i : Fin 3) {v : Outside P} (inB : v∈B) (different : v≠chosen i) :
      G.Adj (chosen i).val v.val := by
    have entry : v∈B.erase (chosen i) := Finset.mem_erase.mpr ⟨different,inB⟩
    rw [←full i] at entry
    exact (Finset.mem_filter.mp entry).2
  have heavy (i : Fin 3) : 10≤contacts P (chosen i).val := by
    have exact : outsideContacts P (chosen i).val=15 := by
      rw [←sizeN,full,Finset.card_erase_of_mem (onB i),size]
    have split := degree_split P (chosen i).val
    have low := minimum (chosen i).val
    omega
  have different (i j : Fin 3) (disc : i≠j) : (chosen i).val≠(chosen j).val :=
    fun eq=>disc (distinct (Subtype.ext eq))
  have together := C39P36Contacts.locked G P (chosen 0).val (chosen 1).val (chosen 2).val
    (different 0 1 (by decide)) (chosen 0).property (chosen 1).property (chosen 2).property
    (universal 0 (onB 2) (fun eq=>different 0 2 (by decide) (congrArg Subtype.val eq.symm)))
    (universal 2 (onB 1) (fun eq=>different 1 2 (by decide) (congrArg Subtype.val eq)))
    absent (by have x:=heavy 0;have y:=heavy 1;omega)
  have anchors (v : Outside P) (inB : v∈B) (j : Fin 37) (hit : G.Adj v.val (P.vertex j)) :
      j.val%4=0 := by
    by_cases eq : v=chosen 0
    · subst v
      exact (together.1 j).mp hit
    exact C39P36Contacts.locked_neighbor G P (chosen 0).val v.val (chosen 0).property v.property
      (universal 0 inB eq) absent together.1 j hit
  let cutPath := ((Finset.univ : Finset (Fin 37)).filter fun i=> i.val%4=0).image P.vertex
  let cut := cutPath ∪ ports.image Subtype.val
  have pathCard : cutPath.card≤10 := (Finset.card_image_le).trans (by decide +kernel)
  have portsCard : (ports.image Subtype.val).card≤6 := (Finset.card_image_le).trans (by omega)
  have cutSmall : (cut : Set V).ncard<17 := by
    rw [Set.ncard_coe_finset]
    show (cutPath ∪ ports.image Subtype.val).card<17
    exact lt_of_le_of_lt (Finset.card_union_le _ _) (by omega)
  have startOutside : (chosen 0).val∉cut := by
    intro hit
    rcases Finset.mem_union.mp hit with fromPath|fromPorts
    · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp fromPath
      exact (chosen 0).property i eq
    obtain ⟨v,vPort,eq⟩ := Finset.mem_image.mp fromPorts
    exact noPort 0 ((Subtype.ext eq : v=chosen 0) ▸ vPort)
  let firstPath : Fin 37 := ⟨1,by decide⟩
  have endOutside : P.vertex firstPath∉cut := by
    intro hit
    rcases Finset.mem_union.mp hit with fromPath|fromPorts
    · obtain ⟨i,iGrid,eq⟩ := Finset.mem_image.mp fromPath
      have grid := (Finset.mem_filter.mp iGrid).2
      have matchIndex := P.injective eq
      subst i
      exact (by decide : ¬firstPath.val%4=0) grid
    obtain ⟨v,_,eq⟩ := Finset.mem_image.mp fromPorts
    exact v.property firstPath eq.symm
  let remaining : Set V := (cut : Set V)ᶜ
  let K := G.induce remaining
  let a : remaining := ⟨(chosen 0).val,startOutside⟩
  let b : remaining := ⟨P.vertex firstPath,endOutside⟩
  let shore (x : V) : Prop := ∃ v∈B,(v : V)=x
  have closedEdge (s t : remaining) (edge : K.Adj s t) (start : shore s.val) :
      shore t.val := by
    obtain ⟨v,vB,vs⟩ := start
    have edge' : G.Adj v.val t.val := by
      rw [vs]
      exact edge
    have vNoPort : v∉ports := by
      intro port
      exact s.property (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v,port,vs⟩))
    have tFree (j : Fin 37) : P.vertex j≠t.val := by
      intro eq
      have touches : G.Adj v.val (P.vertex j) := eq.symm ▸ edge'
      have grid := anchors v vB j touches
      exact t.property (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,grid⟩,eq⟩))
    let w : Outside P := ⟨t.val,tFree⟩
    have wB : w∈B := trapped v vB vNoPort w edge'
    exact ⟨w,wB,rfl⟩
  have propagate {s t : remaining} (walk : K.Walk s t) :
      shore s.val → shore t.val := by
    induction walk with
    | nil => exact id
    | cons edge tail ih => exact fun inside=>ih (closedEdge _ _ edge inside)
  obtain ⟨walk⟩ := (network (cut : Set V) cutSmall).preconnected a b
  obtain ⟨end',_,eq⟩ := propagate walk ⟨chosen 0,onB 0,rfl⟩
  exact False.elim (end'.property firstPath eq.symm)

theorem support {V : Type u} [Fintype V] (G : SimpleGraph V) (P : Path G.Adj (36+1))
    (D : EvenExteriorBlock.Block G P 15)
    (high : ∀ i,15≤outsideContacts P (D.labels i).val)
    (minimum : ∀ v,25≤degree G.Adj v) (order : Fintype.card V≤94)
    (network : ∀ A : Set V,A.ncard<17 → (G.induce Aᶜ).Connected)
    (absent : ¬Extends P) :
    ∃ S : Finset V,17≤S.card ∧ (∀ k,P.vertex k∉S) ∧ C30EarAugment.SafeSupport G S := by
  classical
  let H := GraphPathComponents.outsideGraph G P
  let B := (c39ExistingBlock% Erdos556External.C30BlockSupport.blockSupport) D
  have Bsize : B.card=D.order := (c39ExistingBlock% Erdos556External.C30BlockSupport.card_block) D
  have Bsafe : C30EarAugment.SafeSupport H B :=
    (c39ExistingBlock% Erdos556External.C30BlockSupport.safe_block) D (by decide)
  have package (S : Finset (Outside P)) (enough : 17≤S.card)
      (safe : C30EarAugment.SafeSupport H S) :
      ∃ T : Finset V,17≤T.card ∧ (∀ k,P.vertex k∉T) ∧ C30EarAugment.SafeSupport G T := by
    refine ⟨S.image Subtype.val,?_,?_,(c39ExistingBlock% Erdos556External.C30BlockSupport.lift_safe) S safe⟩
    · rwa [Finset.card_image_of_injective _ Subtype.val_injective]
    intro k mem
    obtain ⟨v,_,same⟩ := Finset.mem_image.mp mem
    exact v.property k same.symm
  by_cases enough : 17≤B.card
  · exact package B enough Bsafe
  have inside : ∀ v,6≤degree H.Adj v := exterior_degree G P minimum absent
  have count := card_outside P
  have coreHigh (x : Outside P) (mem : x∈B) : 15≤outsideContacts P x.val := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show x∈Finset.univ.image D.labels from mem)
    exact high i
  have start : ∃ S : Finset (Outside P),B⊆S ∧ 16≤S.card ∧ C30EarAugment.SafeSupport H S := by
    by_cases short : D.order=15
    · have good : Fintype.card (Outside P)<B.card+B.card*6 := by omega
      obtain ⟨S,contains,more,stable⟩ :=
        C30EarAugment.augment_small_block H B Bsafe inside
          ((c39ExistingBlock% Erdos556External.C30BlockSupport.external_neighbor) D short high) good
      exact ⟨S,contains,by omega,stable⟩
    have large := D.large
    exact ⟨B,fun _ h=>h,by omega,Bsafe⟩
  obtain ⟨S,include',size,stay⟩ := start
  by_cases soon : 17≤S.card
  · exact package S soon stay
  obtain ⟨T,_,more,ready⟩ := enlarge G P S B include' (by omega)
    (by have large:=D.large;omega) stay coreHigh minimum order network absent
  exact package T more ready

#print axioms enlarge
#print axioms support
end Erdos556External.C39SecondEar36
