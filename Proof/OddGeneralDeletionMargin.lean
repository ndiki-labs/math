module
import all Erdos556External.ActualCoreComponents
import all Erdos556External.ModerateOddSeed

/-! On the shortest odd base, a vertex outside the deleted set
misses one endpoint of each of its disjoint internal edges. -/
namespace Erdos556External.OddGeneralDeletionMargin

open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents
open TwoPathExtension (degree)
open scoped Classical
set_option autoImplicit false

private theorem deleted_count {V:Type} [Fintype V] {G:SimpleGraph V} {t:Nat}
    (T:OddBase G t):T.deleted.ncard=2*t-1 := by
  classical
  let a:Fin (2*t+1):=⟨0,by omega⟩
  let b:Fin (2*t+1):=⟨t,by omega⟩
  let A:Finset (Fin (2*t+1)):=(Finset.univ.erase a).erase b
  have different:b≠a := by
    intro same
    have values:=congrArg Fin.val same
    change t=0 at values
    have h:=T.positive
    omega
  have first:=Finset.card_erase_add_one (s:=Finset.univ) (a:=a) (Finset.mem_univ a)
  have hb:b∈Finset.univ.erase a:=by simp [different]
  have last:=Finset.card_erase_add_one (s:=Finset.univ.erase a) (a:=b) hb
  have equal:{j:Fin (2*t+1)|j.val≠0 ∧ j.val≠t}=(A:Set (Fin (2*t+1))) := by
    apply Set.ext
    intro j
    change (j.val≠0 ∧ j.val≠t) ↔ j∈A
    constructor
    · rintro ⟨zero,middle⟩
      apply Finset.mem_erase.mpr
      refine ⟨?_,Finset.mem_erase.mpr ⟨?_,Finset.mem_univ j⟩⟩
      · intro same
        exact middle (congrArg Fin.val same)
      · intro same
        exact zero (congrArg Fin.val same)
    · intro member
      obtain ⟨notB,inFirst⟩:=Finset.mem_erase.mp member
      obtain ⟨notA,_⟩:=Finset.mem_erase.mp inFirst
      exact ⟨fun h=>notA (Fin.ext h),fun h=>notB (Fin.ext h)⟩
  have counted:T.deleted.ncard=A.card := by
    rw [OddBase.deleted,equal,Set.ncard_image_of_injective _ T.path.injective,Set.ncard_coe_finset]
  simp only [Finset.card_univ,Fintype.card_fin] at first
  change A.card+1=(Finset.univ.erase a).card at last
  omega

private theorem no_triangle {V : Type} {t : Nat} (G : SimpleGraph V)
    (T : OddBase G t) (seed : 2≤t) (x y z : V)
    (xy : G.Adj x y) (xz : G.Adj x z) : ¬G.Adj y z := by
  intro yz
  let R : Path G.Adj 3 := Erdos556.IndexedPaths.ofList [x,y,z]
    ⟨by simp [List.nodup_cons,xy.ne,xz.ne,yz.ne],.cons xy (.cons yz (.single _))⟩ rfl
  have small := T.shortest 1 (by omega) R xz.symm
  omega

private theorem degree_after_deletion_avoiding {V : Type} [Fintype V]
    (G : SimpleGraph V) (D : Set V) (x : ↥(Dᶜ))
    (omitted : V) (inside : omitted∈D) (absent : ¬G.Adj x.val omitted) :
    degree G.Adj x.val≤degree (G.induce Dᶜ).Adj x+(D.ncard-1) := by
  classical
  let old := {y : V // G.Adj x.val y}
  let remaining := {y : ↥(Dᶜ) // (G.induce Dᶜ).Adj x y}
  let removed := D \ {omitted}
  let send : old → Sum remaining removed := fun y =>
    if h : y.val∈D then
      .inr ⟨y.val,h,fun same => absent (by simpa only [Set.mem_singleton_iff.mp same] using y.property)⟩
    else
      .inl ⟨⟨y.val,h⟩,y.property⟩
  let physical : Sum remaining removed → V := Sum.elim (fun y=>y.val.val) Subtype.val
  have agree (y : old) : physical (send y)=y.val := by
    dsimp only [send]
    split_ifs <;> rfl
  have injective : Function.Injective send := by
    intro u v same
    exact Subtype.ext ((agree u).symm.trans ((congrArg physical same).trans (agree v)))
  have count := Fintype.card_le_of_injective send injective
  rw [Fintype.card_sum] at count
  have size : Fintype.card removed=D.ncard-1 := by
    rw [Set.fintypeCard_eq_ncard]
    exact Set.ncard_sdiff_singleton_of_mem inside
  rw [size] at count
  exact count

private theorem degree_after_deletion_avoiding_two {V : Type} [Fintype V]
    (G : SimpleGraph V) (D : Set V) (x : ↥(Dᶜ))
    (a b : V) (different : a≠b) (aIn : a∈D) (bIn : b∈D)
    (aMiss : ¬G.Adj x.val a) (bMiss : ¬G.Adj x.val b) :
    degree G.Adj x.val≤degree (G.induce Dᶜ).Adj x+(D.ncard-2) := by
  classical
  let old := {y : V // G.Adj x.val y}
  let remaining := {y : ↥(Dᶜ) // (G.induce Dᶜ).Adj x y}
  let removed := (D \ {a}) \ {b}
  let send : old → Sum remaining removed := fun y =>
    if h : y.val∈D then
      .inr ⟨y.val,⟨h,fun same => aMiss (by simpa only [Set.mem_singleton_iff.mp same] using y.property)⟩,
        fun same => bMiss (by simpa only [Set.mem_singleton_iff.mp same] using y.property)⟩
    else
      .inl ⟨⟨y.val,h⟩,y.property⟩
  let physical : Sum remaining removed → V := Sum.elim (fun y=>y.val.val) Subtype.val
  have agree (y : old) : physical (send y)=y.val := by
    dsimp only [send]
    split_ifs <;> rfl
  have injective : Function.Injective send := by
    intro u v same
    exact Subtype.ext ((agree u).symm.trans ((congrArg physical same).trans (agree v)))
  have counted := Fintype.card_le_of_injective send injective
  rw [Fintype.card_sum] at counted
  have still : b∈D \ {a} := ⟨bIn,by simpa only [Set.mem_singleton_iff] using different.symm⟩
  have size : Fintype.card removed=D.ncard-2 := by
    change Fintype.card ↥((D \ {a}) \ {b})=D.ncard-2
    rw [Set.fintypeCard_eq_ncard,Set.ncard_sdiff_singleton_of_mem still,Set.ncard_sdiff_singleton_of_mem aIn]
    omega
  rw [size] at counted
  exact counted

private theorem misses_end {V : Type} {G : SimpleGraph V} {t : Nat}
    (T : OddBase G t) (enough : 2≤t) (x a b : V) (edge : G.Adj a b) :
    ∃ y, (y=a ∨ y=b) ∧ ¬G.Adj x y := by
  by_cases incident : G.Adj x a
  · exact ⟨b,Or.inr rfl,fun next=>no_triangle G T enough x a b incident next edge⟩
  exact ⟨a,Or.inl rfl,incident⟩

/-- Deleting the interior of both branches costs at most t neighbours per
remaining vertex. For t=2 or t=3, the shortest base excludes triangles. -/
theorem degree_loss {V : Type} [Fintype V] {G : SimpleGraph V} {t : Nat}
    (T : OddBase G t) (x : ↥(T.deletedᶜ)) :
    degree G.Adj x.val≤degree (G.induce T.deletedᶜ).Adj x+t := by
  have positive := T.positive
  have small := T.small
  have count := deleted_count T
  rcases (show t=1 ∨ t=2 ∨ t=3 by omega) with rfl|rfl|rfl
  · have lost := degree_after_deletion G T.deleted x
    omega
  · let a : V := T.path.vertex 3
    let b : V := T.path.vertex 4
    have aIn : a∈T.deleted := ⟨3,by decide,rfl⟩
    have bIn : b∈T.deleted := ⟨4,by decide,rfl⟩
    have edge : G.Adj a b := T.path.step 3
    obtain ⟨y,same,missing⟩ := misses_end T (by decide) x.val a b edge
    have inDeleted : y∈T.deleted := same.elim (fun e=>e.symm ▸ aIn) (fun e=>e.symm ▸ bIn)
    have lost := degree_after_deletion_avoiding G T.deleted x y inDeleted missing
    omega
  let a : V := T.path.vertex 1
  let b : V := T.path.vertex 2
  let c : V := T.path.vertex 4
  let d : V := T.path.vertex 5
  have aIn : a∈T.deleted := ⟨1,by decide,rfl⟩
  have bIn : b∈T.deleted := ⟨2,by decide,rfl⟩
  have cIn : c∈T.deleted := ⟨4,by decide,rfl⟩
  have dIn : d∈T.deleted := ⟨5,by decide,rfl⟩
  have ab : G.Adj a b := T.path.step 1
  have cd : G.Adj c d := T.path.step 4
  obtain ⟨y,first,missingY⟩ := misses_end T (by decide) x.val a b ab
  obtain ⟨z,second,missingZ⟩ := misses_end T (by decide) x.val c d cd
  have yIn : y∈T.deleted := first.elim (fun e=>e.symm ▸ aIn) (fun e=>e.symm ▸ bIn)
  have zIn : z∈T.deleted := second.elim (fun e=>e.symm ▸ cIn) (fun e=>e.symm ▸ dIn)
  have different : y≠z := by
    intro same
    rcases first with ya|yb <;> rcases second with zc|zd
    · exact (by decide : (1 : Fin 7)≠4) (T.path.injective (ya.symm.trans (same.trans zc)))
    · exact (by decide : (1 : Fin 7)≠5) (T.path.injective (ya.symm.trans (same.trans zd)))
    · exact (by decide : (2 : Fin 7)≠4) (T.path.injective (yb.symm.trans (same.trans zc)))
    exact (by decide : (2 : Fin 7)≠5) (T.path.injective (yb.symm.trans (same.trans zd)))
  have lost := degree_after_deletion_avoiding_two G T.deleted x y z different yIn zIn missingY missingZ
  omega

/-- A raw surplus of 24 leaves the degree and short-path hypotheses used
by the extension lemma. The caller specifies its required absolute degree. -/
theorem after_deletion {V : Type} [Fintype V] {G : SimpleGraph V}
    {t δ required : Nat} (T : OddBase G t) (stock : required+3≤δ)
    (surplus : Fintype.card V+24≤4*δ) (minimum : ∀ v,δ≤degree G.Adj v) :
    required≤δ-t ∧
    (∀ v : ↥(T.deletedᶜ),δ-t≤degree (G.induce T.deletedᶜ).Adj v) ∧
    Fintype.card ↥(T.deletedᶜ)+17≤4*(δ-t) ∧
    (Fintype.card ↥(T.deletedᶜ)+21≤4*(δ-t) ∨
     (∀ x y z,(G.induce T.deletedᶜ).Adj x y → (G.induce T.deletedᶜ).Adj x z →
      ¬(G.induce T.deletedᶜ).Adj y z)) := by
  classical
  have positive := T.positive
  have small := T.small
  have count := deleted_count T
  have order := complement_order T.deleted
  refine ⟨by omega,?_,by omega,?_⟩
  · intro v
    have old := minimum v.val
    have lost := degree_loss T v
    omega
  by_cases single : t=1
  · left
    omega
  right
  intro x y z first second
  exact no_triangle G T (by omega) x.val y.val z.val first second

#print axioms degree_loss
#print axioms after_deletion
end Erdos556External.OddGeneralDeletionMargin
