module
public meta import Lean.PrivateName
import all Erdos556External.BipartiteForwardPacking
import all Erdos556External.BipartiteGRSReduction
import Lean

/-! Christian Hissibini. Exact population and order facts for the
real GRS packing. Both colours lose one vertex per covered pair. -/
namespace Erdos556External.BipartitePackingCounts

open SimpleGraph BipartiteMaximumPathPacking BipartiteForwardPacking
open BipartitePackedSplices BipartiteGRSReduction
open Erdos556.OddWindows
open scoped Classical
set_option autoImplicit false
universe u

macro "packingOrderFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.BipartitePackedSplices name.getId))

abbrev slot {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) (b : Bool) (i : Fin P.pairs) : V :=
  if b then ySlot P i else xSlot P i

theorem slot_part {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) (b : Bool) (i : Fin P.pairs) : side (slot P b i)=b := by
  cases b
  · have even : (2*i.val)%2=0 := by omega
    simpa [slot,even] using P.phase ⟨2*i.val,by have := i.isLt;omega⟩
  · have odd : (2*i.val+1)%2=1 := by omega
    simpa [slot,odd] using P.phase ⟨2*i.val+1,by have := i.isLt;omega⟩

theorem slot_injective {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) (b : Bool) : Function.Injective (slot P b) := by
  intro i j equal
  cases b
  · change xSlot P i=xSlot P j at equal
    have values := congrArg Fin.val (P.path.injective equal)
    change 2*i.val=2*j.val at values
    exact Fin.ext (by omega)
  · change ySlot P i=ySlot P j at equal
    have values := congrArg Fin.val (P.path.injective equal)
    change 2*i.val+1=2*j.val+1 at values
    exact Fin.ext (by omega)

theorem slot_in_support {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) (b : Bool) (i : Fin P.pairs) : slot P b i∈P.support := by
  cases b
  · exact List.mem_ofFn.2 ⟨⟨2*i.val,by have := i.isLt;omega⟩,rfl⟩
  · exact List.mem_ofFn.2 ⟨⟨2*i.val+1,by have := i.isLt;omega⟩,rfl⟩

theorem slot_of_member {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) (b : Bool) {v : V} (mem : v∈P.support) (part : side v=b) :
    ∃ i,slot P b i=v := by
  obtain ⟨j,rfl⟩ := List.mem_ofFn.1 mem
  let i : Fin P.pairs := ⟨j.val/2,by have := j.isLt;omega⟩
  have phase := P.phase j
  cases b
  · have even : j.val%2=0 := by
      by_contra! no
      have h : j.val%2=1 := by omega
      rw [h,part] at phase
      contradiction
    refine ⟨i,?_⟩
    apply congrArg P.path.vertex
    apply Fin.ext
    change 2*(j.val/2)=j.val
    omega
  · have odd : j.val%2=1 := of_decide_eq_true (phase.symm.trans part)
    refine ⟨i,?_⟩
    apply congrArg P.path.vertex
    apply Fin.ext
    change 2*(j.val/2)+1=j.val
    omega

noncomputable def sideVertices {V : Type u} [Fintype V] (side : V → Bool) (b : Bool) : Finset V :=
  Finset.univ.filter (fun v => side v=b)

noncomputable def leftover {V : Type u} [Fintype V] {G : SimpleGraph V} {side : V → Bool}
    (P : Packing G side) (b : Bool) : Finset V :=
  sideVertices side b \ (supports P.paths).toFinset

theorem leftover_iff {V : Type u} [Fintype V] {G : SimpleGraph V} {side : V → Bool}
    (P : Packing G side) (b : Bool) (v : V) :
    v∈leftover P b ↔ side v=b ∧ v∉supports P.paths := by
  simp [leftover,sideVertices]

private theorem path_population {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) (b : Bool) :
    (P.support.toFinset.filter (fun v => side v=b)).card=P.pairs := by
  classical
  have covers : P.support.toFinset.filter (fun v => side v=b)=(Finset.univ : Finset (Fin P.pairs)).image (slot P b) := by
    ext x
    constructor
    · intro present
      obtain ⟨mem,part⟩ := Finset.mem_filter.1 present
      obtain ⟨i,slot⟩ := slot_of_member P b (List.mem_toFinset.1 mem) part
      exact Finset.mem_image.2 ⟨i,Finset.mem_univ _,slot⟩
    · intro present
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 present
      exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 (slot_in_support P b i),slot_part P b i⟩
  rw [covers,Finset.card_image_of_injective _ (slot_injective P b),Finset.card_univ,Fintype.card_fin]

private theorem pack_population {V : Type u} {G : SimpleGraph V} {side : V → Bool} (b : Bool)
    (paths : List (PairedPath G side)) (noRepeat : (supports paths).Nodup) :
    ((supports paths).toFinset.filter (fun v => side v=b)).card=(paths.map PairedPath.pairs).sum := by
  classical
  induction paths with
  | nil => simp [supports]
  | cons P ps ih =>
    have data : (P.support++supports ps).Nodup := noRepeat
    obtain ⟨_,twice,separated⟩ := List.nodup_append.1 data
    have disjoint : Disjoint P.support.toFinset ((supports ps).toFinset) := by
      apply Finset.disjoint_left.2
      intro v first second
      exact separated v (List.mem_toFinset.1 first) v (List.mem_toFinset.1 second) rfl
    have narrower : Disjoint (P.support.toFinset.filter (fun v => side v=b))
        ((supports ps).toFinset.filter (fun v => side v=b)) :=
      disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    change ((P.support++supports ps).toFinset.filter (fun v => side v=b)).card=_
    rw [List.toFinset_append,Finset.filter_union,Finset.card_union_of_disjoint narrower,path_population,ih twice]
    rfl

theorem side_card {V : Type u} [Fintype V] (side : V → Bool) (b : Bool) :
    (sideVertices side b).card=population side b := by
  classical
  rw [population,Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype (sideVertices side b) (by intro v;simp [sideVertices])).symm

theorem counts {V : Type u} [Fintype V] {G : SimpleGraph V} {side : V → Bool}
    (P : Packing G side) (b : Bool) : (leftover P b).card+P.total=population side b := by
  classical
  let used := (supports P.paths).toFinset
  have exactCount := Finset.card_sdiff_add_card_inter (sideVertices side b) used
  have intersection : sideVertices side b∩used=used.filter (fun v => side v=b) := by
    ext v
    simp [sideVertices,and_comm]
  rw [intersection,pack_population b P.paths P.disjoint,side_card] at exactCount
  exact exactCount

theorem ordered {V : Type u} {G : SimpleGraph V} {side : V → Bool} (best : Best G side)
    (pre mid post : List (PairedPath G side)) (P Q : PairedPath G side)
    (place : best.current.paths=pre++P::mid++Q::post) : Q.pairs≤P.pairs := by
  have first : (Q::mid++P::post).Perm (Q::P::mid++post) := List.Perm.cons Q List.perm_middle
  have middle : (Q::P::mid++post).Perm (P::Q::mid++post) := List.Perm.swap P Q _
  have last : (P::Q::mid++post).Perm (P::mid++Q::post) :=
    List.Perm.cons P List.perm_middle.symm
  have pathPermutation := ((first.trans middle).trans last).append_left pre
  have original : best.current.paths=pre++(P::(mid++Q::post)) :=
    place.trans ((packingOrderFact% Erdos556External.BipartitePackedSplices.packing_reassoc) _ _ _ _)
  have supportPermutation :
      (supports (pre++(Q::(mid++P::post)))).Perm (supports best.current.paths) := by
    rw [original]
    exact pathPermutation.flatMap (fun _ _ => List.Perm.refl _)
  exact (packingOrderFact% Erdos556External.BipartitePackedSplices.no_growth)
    best pre (mid++Q::post) (mid++P::post) P Q original supportPermutation

theorem each_short {V : Type u} {G : SimpleGraph V} {side : V → Bool} (c : Nat)
    (absent : ¬Nonempty (Path G.Adj (2*c+2))) (P : PairedPath G side) : P.pairs≤c := by
  by_contra! greater
  let segment := slice P 0 (c+1) (by omega) (by omega)
  have openPath : Path G.Adj (2*(c+1)) := segment.path
  exact absent ⟨(show 2*(c+1)=2*c+2 by omega) ▸ openPath⟩

#check counts
#print axioms counts
#check ordered
#print axioms ordered

end Erdos556External.BipartitePackingCounts
