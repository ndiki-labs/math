module
public meta import Lean.PrivateName
import all C33Universal
import all C28SecondEar
import all C30BlockSupport

namespace Erdos556External.C33SecondEar
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
universe u

macro "c33ExistingBlock%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C30BlockSupport name.getId))

private theorem exterior_degree {V : Type u} [Fintype V] (G : SimpleGraph V) {p : Nat} (low : 28≤p) (roof : p≤30)
    (P : Path G.Adj (p+1)) (minimum : ∀ v,23≤degree G.Adj v)
    (absent : ¬Extends P) (v : Outside P) :
    6≤degree (GraphPathComponents.outsideGraph G P).Adj v := by
  have split := degree_split P v.val
  have sparse := BicycleLengthBound.contacts_sparse G P absent v.val v.property
  have old := minimum v.val
  change 6≤outsideContacts P v.val
  omega

theorem enlarge {V : Type u} [Fintype V] (G : SimpleGraph V) {p : Nat} (low : 28≤p) (roof : p≤30) (P : Path G.Adj (p+1))
    (B core : Finset (Outside P)) (sub : core⊆B) (size : B.card=16) (coreSize : 15≤core.card)
    (safe : C30EarAugment.SafeSupport (GraphPathComponents.outsideGraph G P) B)
    (high : ∀ x∈core,15≤outsideContacts P x.val)
    (minimum : ∀ v,23≤degree G.Adj v) (order : Fintype.card V≤86)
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
  have inside : ∀ v,6≤degree H.Adj v := exterior_degree G low roof P minimum absent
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
  have heavy (i : Fin 3) : 8≤contacts P (chosen i).val := by
    have exact : outsideContacts P (chosen i).val=15 := by
      rw [←sizeN,full,Finset.card_erase_of_mem (onB i),size]
    have split := degree_split P (chosen i).val
    have low := minimum (chosen i).val
    omega
  have different (i j : Fin 3) (disc : i≠j) : (chosen i).val≠(chosen j).val :=
    fun eq=>disc (distinct (Subtype.ext eq))
  have symm : ∀ a b : V,G.Adj a b → G.Adj b a := fun _ _ e=>e.symm
  have loopless : ∀ v : V,¬G.Adj v v := fun _=>G.irrefl
  let hit (v : Outside P) (a : Fin (p+1)) := G.Adj v.val (P.vertex a)
  have forbid (i : Fin 3) (v : Outside P) (inB : v∈B) (diff : v≠chosen i)
      (a b : Fin (p+1)) (u : hit (chosen i) a) (w : hit v b)
      (same : a.val/4=b.val/4) : a=b := by
    have adjacent:=universal i inB diff
    obtain ⟨j,ne,other⟩ : ∃ j : Fin 3,j≠i ∧ chosen j≠v := by
      by_contra! none
      have h (a b : Fin 3) (ha : a≠i) (hb : b≠i) : a=b :=
        distinct ((none a ha).trans (none b hb).symm)
      have :=h 0 1
      have :=h 1 2
      have :=h 0 2
      omega
    have first := universal i (onB j) (fun h=>ne (distinct h))
    have last := universal j inB (Ne.symm other)
    have dis : (chosen i).val≠v.val := fun eq=>diff (Subtype.ext eq.symm)
    by_cases close : a.val+1=b.val
    · exact (absent (two_fresh_link symm loopless P _ _ (chosen i).property v.property
        adjacent a b (by omega) (by omega) u w)).elim
    by_cases close' : b.val+1=a.val
    · exact (absent (two_fresh_link symm loopless P _ _ v.property (chosen i).property
        adjacent.symm b a (by omega) (by omega) w u)).elim
    by_cases forward : a.val<b.val
    · exact (absent (CommonNeighborExtension.via_common symm loopless P _ _ _ dis
        (chosen i).property v.property (chosen j).property first last a b (by omega) (by omega) u w)).elim
    by_cases backward : b.val<a.val
    · exact (absent (CommonNeighborExtension.via_common symm loopless P _ _ _ dis.symm
        v.property (chosen i).property (chosen j).property last.symm first.symm b a (by omega) (by omega) w u)).elim
    exact Fin.ext (by omega)
  have sat : ∀ i (b : Fin 8), ∃ a,hit (chosen i) a ∧ a.val/4=b.val := by
    apply C33Universal.saturated roof
    · intro i
      have eq : contacts P (chosen i).val=(Finset.univ.filter (hit (chosen i))).card := by
        unfold contacts
        exact Fintype.card_of_subtype _ (by intro a;simp [hit])
      exact (heavy i).trans_eq eq
    · intro i a b u w adj
      exact absent (CommonNeighborExtension.consecutive symm P _ (chosen i).property a b adj u w)
    · intro i j ne a b u w e
      exact forbid i _ (onB j) (fun h=>ne (distinct h).symm) a b u w e
  choose anchor land cells using sat
  have anchors (v : Outside P) (inB : v∈B) (j : Fin (p+1)) (edge : G.Adj v.val (P.vertex j)) :
      j∈Finset.univ.image (anchor 0) := by
    let b : Fin 8:=⟨j.val/4,by omega⟩
    refine Finset.mem_image.mpr ⟨b,Finset.mem_univ _,?_⟩
    by_cases eq : v=chosen 0
    · subst v
      have a : anchor 0 b=anchor 1 b := forbid 0 _ (onB 1)
        (fun h=> (by decide : (1 : Fin 3)≠0) (distinct h)) _ _ (land 0 b) (land 1 b)
        ((cells 0 b).trans (cells 1 b).symm)
      exact a.trans (forbid 1 _ (onB 0) (fun h=> (by decide : (0 : Fin 3)≠1) (distinct h))
        _ _ (land 1 b) edge (cells 1 b))
    exact forbid 0 v inB eq _ _ (land 0 b) edge (cells 0 b)
  let used := Finset.univ.image (anchor 0)
  have few : used.card≤8 := Finset.card_image_le.trans (by simp)
  let cutPath := used.image P.vertex
  let cut := cutPath ∪ ports.image Subtype.val
  have pathCard : cutPath.card≤8 := Finset.card_image_le.trans few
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
  have missing : ∃ j : Fin (p+1), j∉used := by
    by_contra! all
    have a:=Finset.card_le_card (show Finset.univ⊆used from fun j _=>all j)
    simp at a
    omega
  obtain ⟨firstPath,outsidePath⟩ := missing
  have endOutside : P.vertex firstPath∉cut := by
    intro hit
    rcases Finset.mem_union.mp hit with fromPath|fromPorts
    · obtain ⟨i,iGrid,eq⟩ := Finset.mem_image.mp fromPath
      exact outsidePath ((P.injective eq) ▸ iGrid)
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
    have tFree (j : Fin (p+1)) : P.vertex j≠t.val := by
      intro eq
      have touches : G.Adj v.val (P.vertex j) := eq.symm ▸ edge'
      have grid := anchors v vB j touches
      exact t.property (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨j,grid,eq⟩))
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

theorem support {V : Type u} [Fintype V] (G : SimpleGraph V) {p : Nat} (low : 28≤p) (roof : p≤30) (P : Path G.Adj (p+1))
    (D : EvenExteriorBlock.Block G P 15)
    (high : ∀ i,15≤outsideContacts P (D.labels i).val)
    (minimum : ∀ v,23≤degree G.Adj v) (order : Fintype.card V≤86)
    (network : ∀ A : Set V,A.ncard<17 → (G.induce Aᶜ).Connected)
    (absent : ¬Extends P) :
    ∃ S : Finset V,17≤S.card ∧ (∀ k,P.vertex k∉S) ∧ C30EarAugment.SafeSupport G S := by
  classical
  let H := GraphPathComponents.outsideGraph G P
  let B := (c33ExistingBlock% Erdos556External.C30BlockSupport.blockSupport) D
  have Bsize : B.card=D.order := (c33ExistingBlock% Erdos556External.C30BlockSupport.card_block) D
  have Bsafe : C30EarAugment.SafeSupport H B :=
    (c33ExistingBlock% Erdos556External.C30BlockSupport.safe_block) D (by decide)
  have package (S : Finset (Outside P)) (enough : 17≤S.card)
      (safe : C30EarAugment.SafeSupport H S) :
      ∃ T : Finset V,17≤T.card ∧ (∀ k,P.vertex k∉T) ∧ C30EarAugment.SafeSupport G T := by
    refine ⟨S.image Subtype.val,?_,?_,(c33ExistingBlock% Erdos556External.C30BlockSupport.lift_safe) S safe⟩
    · rwa [Finset.card_image_of_injective _ Subtype.val_injective]
    intro k mem
    obtain ⟨v,_,same⟩ := Finset.mem_image.mp mem
    exact v.property k same.symm
  by_cases enough : 17≤B.card
  · exact package B enough Bsafe
  have inside : ∀ v,6≤degree H.Adj v := exterior_degree G low roof P minimum absent
  have count := card_outside P
  have coreHigh (x : Outside P) (mem : x∈B) : 15≤outsideContacts P x.val := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show x∈Finset.univ.image D.labels from mem)
    exact high i
  have start : ∃ S : Finset (Outside P),B⊆S ∧ 16≤S.card ∧ C30EarAugment.SafeSupport H S := by
    by_cases short : D.order=15
    · have good : Fintype.card (Outside P)<B.card+B.card*6 := by omega
      obtain ⟨S,contains,more,stable⟩ :=
        C30EarAugment.augment_small_block H B Bsafe inside
          ((c33ExistingBlock% Erdos556External.C30BlockSupport.external_neighbor) D short high) good
      exact ⟨S,contains,by omega,stable⟩
    have large := D.large
    exact ⟨B,fun _ h=>h,by omega,Bsafe⟩
  obtain ⟨S,include',size,stay⟩ := start
  by_cases soon : 17≤S.card
  · exact package S soon stay
  obtain ⟨T,_,more,ready⟩ := enlarge G low roof P S B include' (by omega)
    (by have large:=D.large;omega) stay coreHigh minimum order network absent
  exact package T more ready

#print axioms enlarge
#print axioms support
end Erdos556External.C33SecondEar
