module
import all Erdos556External.Even47DetourIncidence

namespace Erdos556External.C36Q3Keep
open scoped Classical
set_option autoImplicit false

noncomputable def kept {p : Nat} (full : Fin (p+1)→Prop) : Finset (Fin (p+1)) :=
  Finset.univ.filter fun j=>∃ a,full a ∧ j≠a ∧ j.val ≤ a.val+5 ∧ a.val ≤ j.val+5

theorem mem_kept {p : Nat} (full : Fin (p+1)→Prop) (j : Fin (p+1)) :
    j∈kept full ↔ ∃ a,full a ∧ j≠a ∧ j.val ≤ a.val+5 ∧ a.val ≤ j.val+5 := by
  simp [kept]

private def before {p : Nat} (a : Fin (p+1)) (i : Fin 5) : Fin (p+1) :=
  ⟨a.val-(i.val+1),by have h:=a.isLt;omega⟩

private def after {p : Nat} (a : Fin (p+1)) (right : a.val+5≤p) (i : Fin 5) : Fin (p+1) :=
  ⟨a.val+i.val+1,by have h:=i.isLt;omega⟩

private theorem before_once {p : Nat} (a : Fin (p+1)) (left : 5≤a.val) :
    Function.Injective (before a) := by
  intro i j equal
  have eq := congrArg Fin.val equal
  change a.val-(i.val+1)=a.val-(j.val+1) at eq
  exact Fin.ext (by have h:=i.isLt;have h':=j.isLt;omega)

private theorem after_once {p : Nat} (a : Fin (p+1)) (right : a.val+5≤p) :
    Function.Injective (after a right) := by
  intro i j equal
  have eq := congrArg Fin.val equal
  change a.val+i.val+1=a.val+j.val+1 at eq
  exact Fin.ext (by omega)

private theorem before_mem {p : Nat} {full : Fin (p+1)→Prop} (a : Fin (p+1)) (ha : full a)
    (left : 5≤a.val) (i : Fin 5) : before a i∈kept full := by
  apply (mem_kept full _).2
  have idx := i.isLt
  refine ⟨a,ha,?_,?_,?_⟩ <;> try (dsimp [before];omega)
  intro equal
  have same := congrArg Fin.val equal
  change a.val-(i.val+1)=a.val at same
  omega

private theorem after_mem {p : Nat} {full : Fin (p+1)→Prop} (a : Fin (p+1)) (ha : full a)
    (right : a.val+5≤p) (i : Fin 5) : after a right i∈kept full := by
  apply (mem_kept full _).2
  have idx := i.isLt
  refine ⟨a,ha,?_,?_,?_⟩ <;> try (dsimp [after];omega)
  intro equal
  have same := congrArg Fin.val equal
  change a.val+i.val+1=a.val at same
  omega

theorem five {p : Nat} (full : Fin (p+1)→Prop) (long : 10≤p) (a : Fin (p+1)) (ha : full a) :
    5≤(kept full).card := by
  classical
  by_cases left : 5≤a.val
  · let f (i : Fin 5) : ↥(kept full) := ⟨before a i,before_mem a ha left i⟩
    have count := Fintype.card_le_of_injective f (fun _ _ h=>
      before_once a left (congrArg Subtype.val h))
    simpa only [Fintype.card_fin,Fintype.card_coe] using count
  have right : a.val+5≤p := by omega
  let f (i : Fin 5) : ↥(kept full) := ⟨after a right i,after_mem a ha right i⟩
  have count := Fintype.card_le_of_injective f (fun _ _ h=>
    after_once a right (congrArg Subtype.val h))
  simpa only [Fintype.card_fin,Fintype.card_coe] using count

private def around {p : Nat} (a : Fin (p+1)) (right : a.val+5≤p) : Fin 5 ⊕ Fin 5→Fin (p+1) :=
  Sum.elim (before a) (after a right)

private theorem around_once {p : Nat} (a : Fin (p+1)) (left : 5≤a.val) (right : a.val+5≤p) :
    Function.Injective (around a right) := by
  rintro (i|i) (j|j) same
  · exact congrArg Sum.inl (before_once a left same)
  · have eq := congrArg Fin.val same
    change a.val-(i.val+1)=a.val+j.val+1 at eq
    omega
  · have eq := congrArg Fin.val same
    change a.val+i.val+1=a.val-(j.val+1) at eq
    omega
  exact congrArg Sum.inr (after_once a right same)

private theorem around_mem {p : Nat} {full : Fin (p+1)→Prop} (a : Fin (p+1)) (ha : full a)
    (left : 5≤a.val) (right : a.val+5≤p) : ∀ i,around a right i∈kept full
  | Sum.inl i => before_mem a ha left i
  | Sum.inr i => after_mem a ha right i

theorem ten {p : Nat} (full : Fin (p+1)→Prop) (a : Fin (p+1)) (ha : full a)
    (left : 5≤a.val) (right : a.val+5≤p) : 10≤(kept full).card := by
  classical
  let f (i : Fin 5 ⊕ Fin 5) : ↥(kept full) := ⟨around a right i,around_mem a ha left right i⟩
  have count := Fintype.card_le_of_injective f (fun _ _ h=>
    around_once a left right (congrArg Subtype.val h))
  simpa only [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe] using count

theorem fifteen {p : Nat} (full : Fin (p+1)→Prop) (a b : Fin (p+1))
    (ha : full a) (hb : full b) (left : 5≤a.val) (separated : a.val+5≤b.val)
    (right : b.val+5≤p) : 15≤(kept full).card := by
  classical
  have rightA : a.val+5≤p := by omega
  let g : (Fin 5 ⊕ Fin 5) ⊕ Fin 5→Fin (p+1) := Sum.elim (around a rightA) (after b right)
  have once : Function.Injective g := by
    have cross (u : Fin 5 ⊕ Fin 5) (v : Fin 5) : around a rightA u≠after b right v := by
      intro same
      have eq := congrArg Fin.val same
      rcases u with u|u
      · change a.val-(u.val+1)=b.val+v.val+1 at eq
        omega
      change a.val+u.val+1=b.val+v.val+1 at eq
      have bound := u.isLt
      omega
    rintro (u|u) (v|v) same
    · exact congrArg Sum.inl (around_once a left rightA same)
    · exact (cross u v same).elim
    · exact (cross v u same.symm).elim
    exact congrArg Sum.inr (after_once b right same)
  have covered : ∀ i,g i∈kept full
    | Sum.inl z => around_mem a ha left rightA z
    | Sum.inr z => after_mem b hb right z
  let f (i : (Fin 5 ⊕ Fin 5) ⊕ Fin 5) : ↥(kept full) := ⟨g i,covered i⟩
  have count := Fintype.card_le_of_injective f (fun _ _ h=>once (congrArg Subtype.val h))
  simpa only [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe] using count

noncomputable def inner {p : Nat} (F : Finset (Fin (p+1))) : Finset (Fin (p+1)) :=
  F.filter fun a=>5≤a.val ∧ a.val+5≤p

theorem inner_count {p : Nat} (F : Finset (Fin (p+1)))
    (spread : ∀ a∈F,∀ b∈F,a≠b → a.val+5≤b.val ∨ b.val+5≤a.val) :
    F.card≤(inner F).card+2 := by
  classical
  let L := F.filter fun a=>a.val<5
  let R := F.filter fun a=>p<a.val+5
  have left : L.card≤1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra different
    have al := (Finset.mem_filter.mp ha).2
    have bl := (Finset.mem_filter.mp hb).2
    rcases spread a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 different with h|h <;> omega
  have right : R.card≤1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra different
    have al := (Finset.mem_filter.mp ha).2
    have bl := (Finset.mem_filter.mp hb).2
    have ab := a.isLt
    have bb := b.isLt
    rcases spread a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 different with h|h <;> omega
  have covered : F⊆(inner F∪L)∪R := by
    intro i mem
    by_cases left : 5 ≤ i.val
    · by_cases right : i.val+5 ≤ p
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem,left,right⟩))
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem,by omega⟩)
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem,by omega⟩))
  have total := Finset.card_le_card covered
  have first := Finset.card_union_le (inner F) L
  have second := Finset.card_union_le (inner F∪L) R
  omega

#print axioms five
#print axioms ten
#print axioms fifteen
end Erdos556External.C36Q3Keep
