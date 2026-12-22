module
import all OddSingleShore
import all C13TriangleBook
import all Erdos556External.CutEdgeBudget

namespace Erdos556External.C19WideShore
open Erdos556 RamseyC9
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000

abbrev V:=Fin 73
variable {colour : Erdos556.EdgeColouring 73} {sym : ∀ x y,colour x y=colour y x} {blue : Fin 3}
  {G : Graph 73} {A B E : Finset V} {f : V→V}

def Free (G : Graph 73) (A : Finset V) := ∀ x∈A,∀ y∈A,¬G.Adj x y

structure Frame (G : Graph 73) (A B E : Finset V) (f : V→V) : Prop where
  left : Free G A
  right : Free G B
  sep : Disjoint A B
  off : Disjoint (A∪B) E
  total : A.card+B.card+E.card=73
  anchored : ∀ x∈E,∀ y∈E,G.Adj x y→f x=f y
  touch : ∀ x∈E,∀ a∈A∪B,G.Adj x a→a=f x
  stable : ∀ X : Finset V,Free G X → X.card≤32
  clear : ∀ U W : Finset V,Free G U → Disjoint U W →
    (∀ x∈W,∀ y∈U,¬G.Adj x y) → 28≤U.card → U.card+W.card≤36

theorem clear (no : ¬MonochromaticCycle 19 colour)
    (U W : Finset V) (stable : Free (colourGraph colour sym blue) U) (apart : Disjoint U W)
    (away : ∀ x∈W,∀ y∈U,¬(colourGraph colour sym blue).Adj x y)
    (large : 28≤U.card) : U.card+W.card≤36 := by
  by_contra! few
  have eq := Finset.card_union_of_disjoint apart
  exact OddSingleShore.impossible (by decide : 6≤9) sym blue U.toList (U∪W).toList
    (Finset.nodup_toList _) (Finset.nodup_toList _)
    (fun _ hx=>Finset.mem_toList.mpr (Finset.mem_union_left _ (Finset.mem_toList.mp hx)))
    (by simpa) (by rw [Finset.length_toList];omega) (by
      intro x hx y hy ne edge
      rcases Finset.mem_union.mp (Finset.mem_toList.mp hx) with good|good
      · exact stable _ good y (Finset.mem_toList.mp hy) ⟨ne,edge⟩
      exact away _ good y (Finset.mem_toList.mp hy) ⟨ne,edge⟩) no

section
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
    (safe : ∀ x∈W,f x∉U) (large : 28≤U.card) : U.card+W.card≤36 := by
  exact F.clear U W (fun _ hx _ hy=>F.left _ (sub hx) _ (sub hy))
    (F.off.mono (sub.trans Finset.subset_union_left) ext) (by
      intro x hx y hy e
      exact safe x hx ((F.touch _ (ext hx) _ (Finset.mem_union_left _ (sub hy)) e) ▸ hy)) large

end

namespace Weak

structure Thin (G : Graph 73) (A B E : Finset V) (f : V→V) : Prop where
  left : Free G A
  right : Free G B
  sep : Disjoint A B
  off : Disjoint (A∪B) E
  total : A.card+B.card+E.card=73
  anchored : ∀ x∈E,∀ y∈E,G.Adj x y→
    ((f x∈A ∧ f y∈A) ∨ (f x∈B ∧ f y∈B)) → f x=f y
  touch : ∀ x∈E,∀ a∈A∪B,G.Adj x a→a=f x
  stable : ∀ X : Finset V,Free G X → X.card≤32
  clear : ∀ U W : Finset V,Free G U → Disjoint U W →
    (∀ x∈W,∀ y∈U,¬G.Adj x y) → 28≤U.card → U.card+W.card≤36

variable (F : Thin G A B E f)
include F

theorem flip : Thin G B A E f where
  left := F.right
  right := F.left
  sep := F.sep.symm
  off := by rw [Finset.union_comm];exact F.off
  total := by rw [add_comm B.card];exact F.total
  anchored := fun x hx y hy edge same=>F.anchored x hx y hy edge same.symm
  touch := by rw [Finset.union_comm];exact F.touch
  stable := F.stable
  clear := F.clear

theorem avoid (U W : Finset V) (sub : U⊆A) (ext : W⊆E)
    (safe : ∀ x∈W,f x∉U) (large : 28≤U.card) : U.card+W.card≤36 := by
  exact F.clear U W (fun _ hx _ hy=>F.left _ (sub hx) _ (sub hy))
    (F.off.mono (sub.trans Finset.subset_union_left) ext) (by
      intro x hx y hy e
      exact safe x hx ((F.touch _ (ext hx) _ (Finset.mem_union_left _ (sub hy)) e) ▸ hy)) large

theorem free_count : (A \ E.image f).card≤27 := by
  by_contra! many
  have high:=avoid F (A \ E.image f) E Finset.sdiff_subset (Finset.Subset.refl _) (by
    intro x hx mem
    exact (Finset.mem_sdiff.mp mem).2 (Finset.mem_image_of_mem _ hx)) many
  have l:=F.stable A F.left
  have r:=F.stable B F.right
  have n:=F.total
  omega

theorem anchor_budget : B.card+(A∩E.image f).card≤32 := by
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
    have eq:=F.anchored _ (used u.val u.property) _ (used v.val v.property) edge (Or.inl (by
      rw [labels,labels]
      exact ⟨(Finset.mem_inter.mp u.property).1,(Finset.mem_inter.mp v.property).1⟩))
    rw [labels,labels] at eq
    have same : u=v:=Subtype.ext eq
    subst v
    exact G.loopless _ edge
  have bound:=F.stable _ valid
  rw [Finset.card_union_of_disjoint dis,size] at bound
  exact bound

theorem limit : A.card+B.card≤59 := by
  have left:=free_count F
  have full:=Finset.card_sdiff_add_card_inter A (E.image f)
  have bound:=anchor_budget F
  omega


def row (E : Finset V) (f : V→V) (a : V) := E.filter (fun x=>f x=a)

omit F in
private theorem paid (T E : Finset V) (f : V→V) (sub : T⊆E.image f)
    (pair : ∀ a∈T,∀ b∈T,a≠b→7≤(row E f a).card+(row E f b).card) :
    let cost:=∑ a∈T,(row E f a).card
    T.card≤cost ∧ (2≤T.card → 4*T.card≤cost+1) := by
  have one (a) (ha:a∈T) : 1≤(row E f a).card := by
    obtain ⟨x,hx,eq⟩:=Finset.mem_image.mp (sub ha)
    exact Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,eq⟩⟩
  constructor
  · simpa using Finset.sum_le_sum one
  intro large
  by_cases high : ∀ a∈T,4≤(row E f a).card
  · have e:=Finset.sum_le_sum high
    simp only [Finset.sum_const,smul_eq_mul] at e
    omega
  push Not at high
  obtain ⟨a,ha,few⟩:=high
  have pos:=one _ ha
  have other (b) (hb:b∈T.erase a) : 7-(row E f a).card≤(row E f b).card := by
    obtain ⟨diff,mem⟩:=Finset.mem_erase.mp hb
    have eq:=pair a ha b mem diff.symm
    omega
  have h:=Finset.sum_le_sum other
  rw [Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem ha] at h
  have total:=Finset.sum_erase_add T (fun a=>(row E f a).card) ha
  rcases (show (row E f a).card=1 ∨ (row E f a).card=2 ∨ (row E f a).card=3 by omega)
    with e|e|e <;> rw [e] at h <;>omega

private theorem weight (large : 58≤A.card+B.card) :
    let u := (A \ E.image f).card
    let t := (A ∩ E.image f).card
    let w := ∑ a∈A ∩ E.image f,(row E f a).card
    u≤27 ∧ A.card+B.card≤32+u ∧ (u=27 → 6*t≤w) ∧
    (u=26 → t≤w ∧ (2≤t → 4*t≤w+1)) := by
  let U:=A \ E.image f
  let T:=A ∩ E.image f
  have ceiling:=limit F
  have high:=F.total
  have l:=free_count F
  have touch:=anchor_budget F
  have full:=Finset.card_sdiff_add_card_inter A (E.image f)
  have miss (a : V) (ha : a∈T) : a∉U :=fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp ha).2
  have core (V' : Finset V) (sub : V'⊆A) (many : 28≤V'.card)
      (W : Finset V) (safe : ∀ x∈E, f x∈V' → x∈W) : E.card≤8+W.card := by
    have bound:=avoid F V' (E \ W) sub Finset.sdiff_subset (by
      intro x hx h
      exact (Finset.mem_sdiff.mp hx).2 (safe x (Finset.mem_sdiff.mp hx).1 h)) many
    have total:=Finset.card_sdiff_add_card_inter E W
    have fee:(E∩W).card≤W.card:=Finset.card_le_card Finset.inter_subset_right
    omega
  refine ⟨l,by omega,?_,?_⟩
  · intro residue
    have one (a) (ha:a∈T) : 6≤(row E f a).card := by
      have size : (insert a U).card=28:=by rw [Finset.card_insert_of_notMem (miss a ha),residue]
      have count:=core (insert a U) (Finset.insert_subset (Finset.mem_inter.mp ha).1
        Finset.sdiff_subset) (by omega) (row E f a) (by
          intro x hx h
          have same:=(Finset.mem_insert.mp h).resolve_right (fun h=>
            (Finset.mem_sdiff.mp h).2 (Finset.mem_image_of_mem _ hx))
          exact Finset.mem_filter.mpr ⟨hx,same⟩)
      omega
    have out:=Finset.sum_le_sum one
    simpa only [Finset.sum_const,smul_eq_mul,Nat.mul_comm] using out
  intro residue
  apply paid T E f Finset.inter_subset_right
  intro a ha b hb ne
  have size : (insert a (insert b U)).card=28:=by
    rw [Finset.card_insert_of_notMem (by simp [ne,miss a ha]),Finset.card_insert_of_notMem (miss b hb),residue]
  have count:=core (insert a (insert b U)) (Finset.insert_subset (Finset.mem_inter.mp ha).1
    (Finset.insert_subset (Finset.mem_inter.mp hb).1 Finset.sdiff_subset)) (by omega) (row E f a∪row E f b)
    (by
      intro x hx h
      rcases Finset.mem_insert.mp h with same|h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,same⟩)
      have same:=(Finset.mem_insert.mp h).resolve_right (fun h=>
        (Finset.mem_sdiff.mp h).2 (Finset.mem_image_of_mem _ hx))
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,same⟩))
  have fee:=Finset.card_union_le (row E f a) (row E f b)
  omega

theorem no58 : A.card+B.card≤57 := by
  by_contra! large
  have one:=weight F large
  have two:=weight (flip F) (by omega)
  have cost:=F.total
  have full:=Finset.card_sdiff_add_card_inter A (E.image f)
  have rest:=Finset.card_sdiff_add_card_inter B (E.image f)
  let T:=(A∩E.image f)∪(B∩E.image f)
  have upper : ∑ a∈T,(row E f a).card≤E.card := by
    rw [← Finset.card_biUnion]
    · apply Finset.card_le_card
      intro x hx
      obtain ⟨a,_,h⟩:=Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp h).1
    intro a _ b _ ne
    exact Finset.disjoint_left.mpr (fun _ h k=>ne (((Finset.mem_filter.mp h).2).symm.trans
      (Finset.mem_filter.mp k).2))
  unfold T at upper
  rw [Finset.sum_union (F.sep.mono Finset.inter_subset_left Finset.inter_subset_left)] at upper
  omega

#print axioms no58

end Weak

variable (F : Frame G A B E f)
include F

theorem no58 : A.card+B.card≤57 :=
  Weak.no58 (f:=f) (G:=G) (E:=E) ⟨F.left,F.right,F.sep,F.off,F.total,
    fun x hx y hy edge _=>F.anchored x hx y hy edge,F.touch,F.stable,F.clear⟩

theorem no28 (ha : A.card=28) (hb : B.card=28) : False := by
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

theorem outside (large : 29≤A.card) (x) (hx : x∈E) :
    G.degreeIn E.toList x≤7 := by
  let U:=A.erase (f x)
  let W:=E.filter (fun y=>f y=f x)
  have count : 28≤U.card := by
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

theorem extra (large : 29≤A.card) :
    G.edgeCount ≤ G.edgeCountIn (A∪B).toList + E.card + E.card*7/2 := by
  let L:=(A∪B).toList
  let R:=E.toList
  have part : (L++R).Perm (List.finRange 73) := by
    have nd : (L++R).Nodup := List.nodup_append.mpr
      ⟨Finset.nodup_toList _,Finset.nodup_toList _,fun x hx y hy e=>
        Finset.disjoint_left.mp F.off (Finset.mem_toList.mp hx) (e.symm ▸ Finset.mem_toList.mp hy)⟩
    have size : (L++R).length=(List.finRange 73).length := by
      simp only [L,R,List.length_append,Finset.length_toList,Finset.card_union_of_disjoint F.sep,
        List.length_finRange];exact F.total
    apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange _)).mpr
    intro x
    refine ⟨fun _=>List.mem_finRange _,?_⟩
    intro _
    by_contra out
    have bigger:=(List.nodup_cons.mpr ⟨out,nd⟩).length_le_of_subset
      (show x::(L++R)⊆List.finRange 73 from fun _ _=>List.mem_finRange _)
    rw [List.length_cons] at bigger
    omega
  have upper : 2*G.edgeCountIn R≤E.card*7 := by
    rw [←G.degree_sum]
    have bound:=CutEdgeBudget.row_sum_le R (G.degreeIn R) 7 (fun x h=>outside F large x (Finset.mem_toList.mp h))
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
  change G.edgeCount≤G.edgeCountIn L+E.card+E.card*7/2
  rw [show R.length=E.card from Finset.length_toList _,Nat.mul_one] at cross
  omega

#print axioms no58
#print axioms no28
#print axioms extra
end Erdos556External.C19WideShore
