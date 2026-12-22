module
import all OddSingleShore
import all C13TriangleBook
import all Erdos556External.CutEdgeBudget

namespace Erdos556External.C15WideShore
open Erdos556 RamseyC9
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000

abbrev V:=Fin 57
variable {colour : Erdos556.EdgeColouring 57} {sym : ∀ x y,colour x y=colour y x} {blue : Fin 3}
  {G : Graph 57} {A B E : Finset V} {f : V→V}

def Free (G : Graph 57) (A : Finset V) := ∀ x∈A,∀ y∈A,¬G.Adj x y

structure Frame (G : Graph 57) (A B E : Finset V) (f : V→V) : Prop where
  left : Free G A
  right : Free G B
  sep : Disjoint A B
  off : Disjoint (A∪B) E
  total : A.card+B.card+E.card=57
  anchored : ∀ x∈E,∀ y∈E,G.Adj x y→f x=f y
  touch : ∀ x∈E,∀ a∈A∪B,G.Adj x a→a=f x
  stable : ∀ X : Finset V,Free G X → X.card≤24
  clear : ∀ U W : Finset V,Free G U → Disjoint U W →
    (∀ x∈W,∀ y∈U,¬G.Adj x y) → 22≤U.card → U.card+W.card≤28

theorem clear (no : ¬MonochromaticCycle 15 colour)
    (U W : Finset V) (stable : Free (colourGraph colour sym blue) U) (apart : Disjoint U W)
    (away : ∀ x∈W,∀ y∈U,¬(colourGraph colour sym blue).Adj x y)
    (large : 22≤U.card) : U.card+W.card≤28 := by
  by_contra! few
  have eq := Finset.card_union_of_disjoint apart
  exact OddSingleShore.impossible (by decide : 6≤7) sym blue U.toList (U∪W).toList
    (Finset.nodup_toList _) (Finset.nodup_toList _)
    (fun _ hx=>Finset.mem_toList.mpr (Finset.mem_union_left _ (Finset.mem_toList.mp hx)))
    (by simpa) (by rw [Finset.length_toList];omega) (by
      intro x hx y hy ne edge
      rcases Finset.mem_union.mp (Finset.mem_toList.mp hx) with good|good
      · exact stable _ good y (Finset.mem_toList.mp hy) ⟨ne,edge⟩
      exact away _ good y (Finset.mem_toList.mp hy) ⟨ne,edge⟩) no

variable (F : Frame G A B E f)
include F

theorem flip : Frame G B A E f where
  left := F.right
  right := F.left
  sep := F.sep.symm
  off := by rw [Finset.union_comm];exact F.off
  total := by rw [add_comm B.card];exact F.total
  anchored := F.anchored
  touch := by rw [Finset.union_comm];exact F.touch
  stable := F.stable
  clear := F.clear

theorem avoid (U W : Finset V) (sub : U⊆A) (ext : W⊆E)
    (safe : ∀ x∈W,f x∉U) (large : 22≤U.card) : U.card+W.card≤28 := by
  exact F.clear U W (fun _ hx _ hy=>F.left _ (sub hx) _ (sub hy))
    (F.off.mono (sub.trans Finset.subset_union_left) ext) (by
      intro x hx y hy e
      exact safe x hx ((F.touch _ (ext hx) _ (Finset.mem_union_left _ (sub hy)) e) ▸ hy)) large

theorem free_count : (A \ E.image f).card≤21 := by
  by_contra! many
  have high:=avoid F (A \ E.image f) E Finset.sdiff_subset (Finset.Subset.refl _) (by
    intro x hx mem
    exact (Finset.mem_sdiff.mp mem).2 (Finset.mem_image_of_mem _ hx)) many
  have l:=F.stable A F.left
  have r:=F.stable B F.right
  have n:=F.total
  omega

theorem anchor_budget : B.card+(A∩E.image f).card≤24 := by
  let T:=A ∩ E.image f
  have rep (a) (ha:a∈T) : ∃ x∈E,f x=a := Finset.mem_image.mp (Finset.mem_inter.mp ha).2
  choose g used labels using rep
  let R := (T.attach.image (fun a=>g a.val a.property))
  have size : R.card=T.card := by
    have inj : Function.Injective (fun a:↥T=>g a.val a.property) := by
      intro a b same
      exact Subtype.ext ((labels a.val a.property).symm.trans ((congrArg f same).trans (labels b.val b.property)))
    rw [show R=T.attach.image (fun a=>g a.val a.property) by rfl,
      Finset.card_image_of_injective _ inj,Finset.card_attach]
  have members (x) (hx : x∈R) : x∈E ∧ f x∈A := by
    obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hx
    exact ⟨used a.val a.property,by rw [labels];exact (Finset.mem_inter.mp a.property).1⟩
  have dis : Disjoint B R:=F.off.mono Finset.subset_union_right (fun _ h=>(members _ h).1)
  have between (x) (hx:x∈R) (y) (hy:y∈B) : ¬G.Adj x y := by
    intro link
    have same:=F.touch _ (members _ hx).1 _ (Finset.mem_union_right _ hy) link
    exact Finset.disjoint_left.mp F.sep (members _ hx).2 (same ▸ hy)
  have valid : Free G (B∪R) := by
    intro x hx y hy edge
    rcases Finset.mem_union.mp hx with a|a <;> rcases Finset.mem_union.mp hy with b|b
    · exact F.right _ a _ b edge
    · exact between _ b _ a (G.symmetric edge)
    · exact between _ a _ b edge
    obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp a
    obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp b
    have eq:=F.anchored _ (used u.val u.property) _ (used v.val v.property) edge
    rw [labels,labels] at eq
    have same : u=v:=Subtype.ext eq
    subst v
    exact G.loopless _ edge
  have bound:=F.stable _ valid
  rw [Finset.card_union_of_disjoint dis,size] at bound
  exact bound

theorem limit : A.card+B.card≤45 := by
  have left:=free_count F
  have full:=Finset.card_sdiff_add_card_inter A (E.image f)
  have bound:=anchor_budget F
  omega

theorem marked (big : 45≤A.card+B.card) : (A \ E.image f).card=21 := by
  have low := free_count F
  have full:=Finset.card_sdiff_add_card_inter A (E.image f)
  have ratio:=anchor_budget F
  omega

theorem no45 : A.card+B.card≤44 := by
  by_contra! big
  have ceiling:=limit F
  have n:=F.total
  have l:=marked F big
  have r:=marked (flip F) (by omega)
  let T:=(A∩E.image f)∪(B∩E.image f)
  have ts : T.card=3 := by
    have d : Disjoint (A∩E.image f) (B∩E.image f):=F.sep.mono Finset.inter_subset_left Finset.inter_subset_left
    have lsize:=Finset.card_sdiff_add_card_inter A (E.image f)
    have rsize:=Finset.card_sdiff_add_card_inter B (E.image f)
    rw [show T=(A∩E.image f)∪(B∩E.image f) by rfl,Finset.card_union_of_disjoint d]
    omega
  let row (a : V):=E.filter (fun x=>f x=a)
  have many (a) (ha:a∈T) : 6≤(row a).card := by
    let W:=E.filter (fun x=>f x≠a)
    have sub:W⊆E:=Finset.filter_subset _ _
    have small {X Y : Finset V} (H : Frame G X Y E f) (h:a∈X∩E.image f)
        (size:(X \ E.image f).card=21) : W.card≤6 := by
      let U:=insert a (X \ E.image f)
      have len : U.card=22 := by
        have miss : a∉X \ E.image f:=fun z=>(Finset.mem_sdiff.mp z).2 (Finset.mem_inter.mp h).2
        rw [show U=insert a (X \ E.image f) by rfl,Finset.card_insert_of_notMem miss,size]
      have safe (x) (hx:x∈W) : f x∉U := by
        intro mem
        rcases Finset.mem_insert.mp mem with same|hit
        · exact (Finset.mem_filter.mp hx).2 same
        exact (Finset.mem_sdiff.mp hit).2 (Finset.mem_image_of_mem _ (sub hx))
      have bound:=avoid H U W (Finset.insert_subset (Finset.mem_inter.mp h).1 Finset.sdiff_subset)
        sub safe (by omega)
      omega
    have bound : W.card≤6 := (Finset.mem_union.mp ha).elim (fun h=>small F h l)
      (fun h=>small (flip F) h r)
    have total : (row a).card+W.card=E.card:=Finset.card_filter_add_card_filter_not (s:=E) (fun x=>f x=a)
    omega
  have upper : ∑ a∈T,(row a).card≤E.card := by
    rw [← Finset.card_biUnion]
    · apply Finset.card_le_card
      intro x hx
      obtain ⟨a,_,h⟩:=Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp h).1
    intro a _ b _ ne
    exact Finset.disjoint_left.mpr (fun _ h k=>ne (((Finset.mem_filter.mp h).2).symm.trans
      (Finset.mem_filter.mp k).2))
  have lower:=Finset.sum_le_sum many
  simp only [Finset.sum_const,smul_eq_mul,ts] at lower
  omega

theorem no22 (ha : A.card=22) (hb : B.card=22) : False := by
  have l:=avoid F A (E.filter (fun x=>f x∉A)) (Finset.Subset.refl _)
    (Finset.filter_subset _ _) (fun x h=>(Finset.mem_filter.mp h).2) (by omega)
  have r:=avoid (flip F) B (E.filter (fun x=>f x∉B)) (Finset.Subset.refl _)
    (Finset.filter_subset _ _) (fun x h=>(Finset.mem_filter.mp h).2) (by omega)
  have both : E⊆(E.filter (fun x=>f x∉A))∪(E.filter (fun x=>f x∉B)) := by
    intro x hx
    by_cases h:f x∈A
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,Finset.disjoint_left.mp F.sep h⟩)
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,h⟩)
  have eq:=F.total
  have fee:=(Finset.card_le_card both).trans (Finset.card_union_le _ _)
  omega

theorem outside (large : 23≤A.card) (x) (hx : x∈E) :
    G.degreeIn E.toList x≤5 := by
  let U:=A.erase (f x)
  let W:=E.filter (fun y=>f y=f x)
  have count : 22≤U.card := by
    by_cases h:f x∈A
    · rw [show U=A.erase (f x) by rfl,Finset.card_erase_of_mem h];omega
    rw [show U=A.erase (f x) by rfl,Finset.erase_eq_of_notMem h];omega
  have limit:=avoid F U W (Finset.erase_subset _ _) (Finset.filter_subset _ _)
    (fun y hy h=>(Finset.mem_erase.mp h).1 (Finset.mem_filter.mp hy).2) count
  let D:=E.filter (fun y=>G.Adj x y)
  have inW : insert x D⊆W := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hit
    · exact Finset.mem_filter.mpr ⟨hx,rfl⟩
    obtain ⟨member,link⟩:=Finset.mem_filter.mp hit
    exact Finset.mem_filter.mpr ⟨member,(F.anchored x hx _ member link).symm⟩
  have total:=Finset.card_le_card inW
  have miss : x∉D:=fun h=>G.loopless x (Finset.mem_filter.mp h).2
  rw [Finset.card_insert_of_notMem miss] at total
  have exactDegree : D.card=G.degreeIn E.toList x := by
    have fact : (E.toList.toFinset.filter (fun y=>G.Adj x y)).card=G.degreeIn E.toList x :=
      E.nodup_toList.card_eq_countP
    rwa [Finset.toList_toFinset] at fact
  omega

theorem extra (large : 23≤A.card) :
    G.edgeCount ≤ G.edgeCountIn (A∪B).toList + E.card + E.card*5/2 := by
  let L:=(A∪B).toList
  let R:=E.toList
  have part : (L++R).Perm (List.finRange 57) := by
    have nd : (L++R).Nodup := List.nodup_append.mpr
      ⟨Finset.nodup_toList _,Finset.nodup_toList _,fun x hx y hy e=>
        Finset.disjoint_left.mp F.off (Finset.mem_toList.mp hx) (e.symm ▸ Finset.mem_toList.mp hy)⟩
    have size : (L++R).length=(List.finRange 57).length := by
      simp only [L,R,List.length_append,Finset.length_toList,Finset.card_union_of_disjoint F.sep,
        List.length_finRange];exact F.total
    apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange _)).mpr
    intro x
    refine ⟨fun _=>List.mem_finRange _,?_⟩
    intro _
    by_contra out
    have bigger:=(List.nodup_cons.mpr ⟨out,nd⟩).length_le_of_subset
      (show x::(L++R)⊆List.finRange 57 from fun _ _=>List.mem_finRange _)
    rw [List.length_cons] at bigger
    omega
  have upper : 2*G.edgeCountIn R≤E.card*5 := by
    rw [←G.degree_sum]
    have bound:=CutEdgeBudget.row_sum_le R (G.degreeIn R) 5 (fun x h=>outside F large x (Finset.mem_toList.mp h))
    simpa only [R,Finset.length_toList,Nat.mul_comm] using bound
  have small : ∀ x∈R,G.degreeIn L x≤1 := by
    intro x hx
    apply CutEdgeBudget.simple_degree_le_one G L (Finset.nodup_toList _)
    intro a ha b hb left right
    exact (F.touch _ (Finset.mem_toList.mp hx) _ (Finset.mem_toList.mp ha) left).trans
      (F.touch _ (Finset.mem_toList.mp hx) _ (Finset.mem_toList.mp hb) right).symm
  have cross:=CutEdgeBudget.row_sum_le R (G.degreeIn L) 1 small
  have eq:=G.edgeCountIn_perm part
  rw [Graph.edgeCountIn_finRange,Graph.edgeCountIn_append,CutEdgeBudget.cross_symmetric] at eq
  change G.edgeCountIn L+G.edgeCountIn R+(R.map (G.degreeIn L)).sum=G.edgeCount at eq
  change G.edgeCount≤G.edgeCountIn L+E.card+E.card*5/2
  rw [show R.length=E.card from Finset.length_toList _,Nat.mul_one] at cross
  omega

#print axioms no45
#print axioms no22
#print axioms extra
end Erdos556External.C15WideShore
