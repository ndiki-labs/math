module
import all TeamC38PairCount

/-! Private Erdős #556 collaboration under Christian Hissibini.
The extremal contact pattern on 37 vertices and its exact finite sums. -/
namespace Erdos556External.TeamC38PairCount

open Finset
open scoped BigOperators

def maximumIndependent : Finset I :=
  univ.filter fun i=>i.val<36 ∧ i.val%2=0

def oppositeMax : Finset I :=
  (shift maximumIndependent 2 ∪ shift maximumIndependent (-2))ᶜ

theorem cardinalities :
    maximumIndependent.card=18 ∧ oppositeMax.card=17 ∧
    (exchangeable maximumIndependent oppositeMax).card=32 := by
  decide

theorem classify (A : Finset I) (ha : Disjoint A (shift A 1)) (max : A.card=18) :
    ∃ d : I, shift A d = maximumIndependent := by
  have na : (A ∪ shift A 1)ᶜ.card = 1 := by
    rw [card_compl,ZMod.card,card_union_of_disjoint ha,shift_card,max]
  obtain ⟨p,hp⟩ := card_eq_one.mp na
  let d : I := 36-p
  let T := shift A d
  have ht : Disjoint T (shift T 1) := by
    dsimp only [T]
    rw [shift_add, add_comm d 1, ←shift_add]
    exact disjoint_shift ha d
  have hgap (x : I) : (x∉T ∧ x∉shift T 1) ↔ x=36 := by
    have h : x-d ∈ (A ∪ shift A 1)ᶜ ↔ x-d=p := by rw [hp,mem_singleton]
    rw [mem_compl,mem_union,not_or,shifted] at h
    rw [show x-d-1=x-1-d by rw [sub_sub,sub_sub,add_comm d 1]] at h
    change (x∉shift A d ∧ x∉shift (shift A d) 1) ↔ _
    rw [shifted,shifted,shifted,h]
    dsimp only [d]
    rw [sub_eq_iff_eq_add,add_sub_cancel]
  have band : ∀ (k : Nat), k<36 → ((k:I) ∈ T ↔ k%2=0) := by
    intro k
    induction k with
    | zero =>
      intro _
      have absent := ((hgap 36).mpr rfl).1
      have s0 : (0:I)∉shift T 1 := by
        rw [shifted,show (0:I)-1=36 by decide]
        exact absent
      have t0 : (0:I)∈T := by
        by_contra h
        have contra := (hgap 0).mp ⟨h,s0⟩
        exact (by decide : (0:I)≠36) contra
      simp [t0]
    | succ k ih =>
      intro hk
      have prev := ih (by omega)
      have noGap : (↑(k+1):I) ≠ 36 := by
        intro contra
        have val := congrArg ZMod.val contra
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : k+1<37)] at val
        change k+1=36 at val
        omega
      have s : (↑(k+1):I) ∈ shift T 1 ↔ (k:I)∈T := by
        rw [shifted,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      have flip : (↑(k+1):I) ∈ T ↔ (k:I)∉T := by
        refine ⟨fun y x=>(disjoint_left.mp ht y) (s.mpr x),fun x=>?_⟩
        by_contra y
        exact noGap ((hgap _).mp ⟨y,fun w=>x (s.mp w)⟩)
      have parity : ¬ k%2=0 ↔ (k+1)%2=0 := by omega
      exact flip.trans ((not_congr prev).trans parity)
  refine ⟨d,?_⟩
  change T = _
  ext x
  simp only [maximumIndependent,mem_filter,mem_univ,true_and]
  have z := ZMod.val_lt x
  by_cases small : x.val<36
  · have out := band x.val small
    rw [ZMod.natCast_zmod_val] at out
    exact out.trans (and_iff_right small).symm
  have edge : x = 36 := by
    rw [←ZMod.natCast_zmod_val x]
    exact congrArg (fun k : Nat=>(k:I)) (by omega : x.val=36)
  simp [edge,((hgap 36).mpr rfl).1]
  decide

theorem translate_disjoint {A B : Finset I} {s d : I}
    (h : Disjoint (shift A s) B) : Disjoint (shift (shift A d) s) (shift B d) := by
  rw [shift_add, add_comm d s, ←shift_add]
  exact disjoint_shift h d

theorem upper_pair {A B : Finset I} (ha : Disjoint A (shift A 1))
    (hb : Disjoint B (shift B 1))
    (plus : Disjoint (shift A 2) B) (minus : Disjoint (shift A (-2)) B) :
    A.card+B.card≤35 := by
  by_contra h
  have a := card_independent ha
  have b := card_independent hb
  obtain ⟨d,hd⟩ := classify A ha (by omega)
  have p := translate_disjoint (d:=d) plus
  have q := translate_disjoint (d:=d) minus
  rw [hd] at p q
  have le : shift B d ⊆ oppositeMax := by
    intro x hx
    rw [oppositeMax,mem_compl,mem_union]
    exact fun y=>y.elim (fun h=>(disjoint_left.mp p h) hx)
      (fun h=>(disjoint_left.mp q h) hx)
  have cap := card_le_card le
  rw [shift_card,cardinalities.2.1] at cap
  omega

theorem normalize_high {A B : Finset I} (ha : Disjoint A (shift A 1))
    (hb : Disjoint B (shift B 1))
    (plus : Disjoint (shift A 2) B) (minus : Disjoint (shift A (-2)) B)
    (mass : A.card+B.card=35) :
    (∃ d : I, shift A d = maximumIndependent ∧ shift B d = oppositeMax) ∨
    (∃ d : I, shift B d = maximumIndependent ∧ shift A d = oppositeMax) := by
  have normalize : ∀ P Q : Finset I,
      Disjoint P (shift P 1) → P.card=18 → Q.card=17 →
      Disjoint (shift P 2) Q → Disjoint (shift P (-2)) Q →
      ∃ d : I, shift P d = maximumIndependent ∧ shift Q d = oppositeMax := by
    intro P Q hi cp cq plus minus
    obtain ⟨d,hd⟩ := classify P hi cp
    have p := translate_disjoint (d:=d) plus
    have q := translate_disjoint (d:=d) minus
    rw [hd] at p q
    have le : shift Q d ⊆ oppositeMax := by
      intro x hx
      rw [oppositeMax,mem_compl,mem_union]
      exact fun y=>y.elim (fun h=>(disjoint_left.mp p h) hx)
        (fun h=>(disjoint_left.mp q h) hx)
    refine ⟨d,hd,eq_of_subset_of_card_le le ?_⟩
    rw [shift_card,cardinalities.2.1,cq]
  have a := card_independent ha
  have b := card_independent hb
  by_cases a30 : A.card=18
  · exact Or.inl (normalize A B ha a30 (by omega) plus minus)
  right
  have p := (translate_disjoint (d:=(2:I)) minus).symm
  have q := (translate_disjoint (d:=(-2:I)) plus).symm
  rw [shift_add,show (2:I)+(-2)=0 by decide,shift_zero] at p
  rw [shift_add,show (-2:I)+2=0 by decide,shift_zero] at q
  exact normalize B A hb (by omega) (by omega) p q

def nearGap : Finset I := {33,34,35}

set_option maxRecDepth 2048 in
theorem computed_partition :
    Disjoint nearGap (exchangeable maximumIndependent oppositeMax) ∧ nearGap.card=3 := by
  decide

theorem high_sum_cap {deg : I→Nat}
    (general : ∀ i, deg (i+1)+deg (i+2)≤39)
    (cheap : ∀ i ∈ exchangeable maximumIndependent oppositeMax, deg (i+1)+deg (i+2)≤37)
    (improved : ∀ i ∈ nearGap, deg (i+1)+deg (i+2)≤38) :
    2*((∑ i, deg i)+37)≤1450 := by
  classical
  let S := exchangeable maximumIndependent oppositeMax
  let T := nearGap
  let f : I→Nat := fun i=>deg (i+1)+deg (i+2)
  have low : ∑ i ∈ S, f i ≤ S.card * 37 := by
    calc
      ∑ i ∈ S, f i ≤ ∑ _ ∈ S, 37 := sum_le_sum cheap
      _ = _ := sum_const_nat (fun _ _=>rfl)
  have med : ∑ i ∈ T, f i ≤ T.card * 38 := by
    calc
      ∑ i ∈ T, f i ≤ ∑ _ ∈ T, 38 := sum_le_sum improved
      _ = _ := sum_const_nat (fun _ _=>rfl)
  have high : ∑ i ∈ (S∪T)ᶜ, f i ≤ (37-(S∪T).card)*39 := by
    calc
      ∑ i ∈ (S∪T)ᶜ, f i ≤ ∑ _ ∈ (S∪T)ᶜ, 39 := sum_le_sum (fun i _=>general i)
      _ = _ := by rw [sum_const_nat (fun _ _=>rfl),card_compl,ZMod.card]
  have disj : Disjoint S T := computed_partition.1.symm
  rw [card_union_of_disjoint disj] at high
  have p := sum_sdiff (f:=f) (subset_univ (S∪T))
  change (∑ i ∈ (S∪T)ᶜ, f i) + (∑ i ∈ S∪T, f i) = _ at p
  rw [sum_union disj] at p
  have shift1 := Equiv.sum_comp (Equiv.addRight (1:I)) deg
  have shift2 := Equiv.sum_comp (Equiv.addRight (2:I)) deg
  have total : ∑ i, f i = 2*∑ i, deg i := by
    dsimp only [f]
    rw [sum_add_distrib]
    change (∑ i, deg (i+1)) + (∑ i, deg (i+2)) = _
    change (∑ i, deg (i+1)) = _ at shift1
    change (∑ i, deg (i+2)) = _ at shift2
    rw [shift1,shift2]
    omega
  rw [total] at p
  have cs : S.card=32 := cardinalities.2.2
  have ct : T.card=3 := computed_partition.2
  rw [cs] at low
  rw [ct] at med
  rw [cs,ct] at high
  omega

#print axioms upper_pair
#print axioms normalize_high
#print axioms high_sum_cap

end Erdos556External.TeamC38PairCount
