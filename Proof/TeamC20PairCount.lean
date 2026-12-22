module
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-! Private Erdős #556 collaboration under Christian Hissibini.
Degree count on the retained (cyclic) 19 vertices of a predecessor pair. -/
namespace Erdos556External.TeamC20PairCount

open Finset
open scoped BigOperators

abbrev I := ZMod 19

def shift (S : Finset I) (k : I) : Finset I :=
  S.map (Equiv.addRight k).toEmbedding

theorem shifted {S : Finset I} {k x : I} : x ∈ shift S k ↔ x-k ∈ S := by
  simp only [shift,mem_map,Equiv.toEmbedding_apply]
  change (∃ y∈S, y+k=x) ↔ _
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨x-k, hx, sub_add_cancel _ _⟩

@[simp] theorem shift_card (S : Finset I) (k : I) : (shift S k).card = S.card :=
  card_map _

@[simp] theorem shift_zero (S : Finset I) : shift S 0 = S := by
  ext x
  simp [shifted]

theorem shift_add (S : Finset I) (j k : I) : shift (shift S j) k = shift S (j+k) := by
  ext x
  simp [shifted, sub_sub, add_comm]

theorem disjoint_shift {S T : Finset I} (h : Disjoint S T) (k : I) :
    Disjoint (shift S k) (shift T k) := by
  rw [disjoint_left] at ⊢ h
  exact fun _ x y => h (shifted.mp x) (shifted.mp y)

theorem card_bound (S : Finset I) : S.card ≤ 19 := by
  simpa [ZMod.card] using card_le_univ S

theorem card_independent {S : Finset I} (h : Disjoint S (shift S 1)) :
    S.card≤9 := by
  have b := card_bound (S ∪ shift S 1)
  rw [card_union_of_disjoint h, shift_card] at b
  omega

theorem card_inter_le_by_neighbor {S T : Finset I}
    (hs : Disjoint S (shift S 1)) (hb : Disjoint (shift S 2) T) :
    (S ∩ T).card + 2*S.card ≤ 19 := by
  have disj := disjoint_shift hs 1
  rw [shift_add, show (1: I)+1=2 by decide] at disj
  have cover : S ∩ T ⊆ (shift S 1 ∪ shift S 2)ᶜ := by
    intro x hx
    rw [mem_inter] at hx
    rw [mem_compl, mem_union]
    exact fun h => h.elim ((disjoint_left.mp hs hx.1) ·)
      (fun h2=>(disjoint_left.mp hb h2) hx.2)
  have b := card_le_card cover
  rw [card_compl, ZMod.card, card_union_of_disjoint disj, shift_card, shift_card] at b
  have := card_independent hs
  omega

theorem card_shift_inter {S T : Finset I} (hs : Disjoint S (shift S 1))
    (hb : Disjoint (shift S 2) T) :
    2*S.card+T.card ≤ 19 + (S ∩ shift T (-3)).card := by
  have adj := disjoint_shift hs 2
  rw [shift_add, show (1: I)+2=3 by decide] at adj
  have bound : shift S 3 ∪ T ⊆ (shift S 2)ᶜ := by
    intro x hx
    rw [mem_union] at hx
    rw [mem_compl]
    exact fun y => hx.elim (disjoint_left.mp adj y) (disjoint_left.mp hb y)
  have b := card_le_card bound
  rw [card_compl, ZMod.card, shift_card] at b
  have pay := card_union_add_card_inter (shift S 3) T
  have trans : shift (S ∩ shift T (-3)) 3 = shift S 3 ∩ T := by
    ext x
    simp [shifted, mem_inter]
  rw [←trans, shift_card, shift_card] at pay
  have := card_independent hs
  omega

def exchangeable (A B : Finset I) : Finset I :=
  (A ∩ shift B (-3)) ∪ (B ∩ shift A (-3))

theorem card_exchangeable {A B : Finset I}
    (ha : Disjoint A (shift A 1)) (hb : Disjoint B (shift B 1))
    (ab : Disjoint (shift A 2) B) (ba : Disjoint (shift B 2) A) :
    3*(A.card+B.card)+2*A.card ≤ 57 + (exchangeable A B).card := by
  have p := card_shift_inter ha ab
  have q := card_shift_inter hb ba
  have r := card_union_add_card_inter (A ∩ shift B (-3)) (B ∩ shift A (-3))
  have h : ((A ∩ shift B (-3)) ∩ (B ∩ shift A (-3))) ⊆ A∩B := by
    intro x xh
    simp only [mem_inter] at xh ⊢
    exact ⟨xh.1.1,xh.2.1⟩
  have b := card_le_card h
  have w := card_inter_le_by_neighbor ha ab
  change (exchangeable A B).card + _ = _ at r
  omega

/- Read A and B as the two bits of a cyclic word. The potential of
three successive positions cancels on summation of the local inequality. -/
private def potential (a a' b b' c c' : Bool) : Nat :=
  if a && a' then 0
  else if a || a' then
    (if b || b' then 2 else 4) - (if c || c' then 2 else 0)
  else if b && b' then 2
  else if b || b' then 4 - (if c || c' then 1 else 0)
  else 7 - (if c then 1 else 0) - (if c' then 1 else 0)

set_option maxHeartbeats 1000000 in
private theorem local_price : ∀ a a' b b' c c' d d' : Bool,
    ¬(a ∧ b) → ¬(a' ∧ b') → ¬(b ∧ c) → ¬(b' ∧ c') → ¬(c ∧ d) → ¬(c' ∧ d') →
    ¬(a ∧ c') → ¬(a' ∧ c) → ¬(b ∧ d') → ¬(b' ∧ d) →
    5*((if a then 1 else 0)+(if a' then 1 else 0)) + potential a a' b b' c c' ≤
      3 + 2*(if (a ∧ d') ∨ (a' ∧ d) then 1 else 0) + potential b b' c c' d d' := by
  intro a a' b b' c c' d d'
  cases a <;> cases a' <;> cases b <;> cases b' <;> cases c <;> cases c' <;>
    cases d <;> cases d' <;> decide +kernel

theorem exchange_bound {A B : Finset I}
    (ha : Disjoint A (shift A 1)) (hb : Disjoint B (shift B 1))
    (ab : Disjoint (shift A 2) B) (ba : Disjoint (shift B 2) A) :
    5*(A.card+B.card) ≤ 57+2*(exchangeable A B).card := by
  let a (i : I) := decide (i∈A)
  let b (i : I) := decide (i∈B)
  let E := exchangeable A B
  let pay (i : I) := potential (a i) (b i) (a (i+1)) (b (i+1)) (a (i+2)) (b (i+2))
  let m (T : Finset I) (i : I) : Nat := if i∈T then 1 else 0
  have noAdj (S : Finset I) (h : Disjoint S (shift S 1)) (i : I) :
      ¬ (i∈S ∧ i+1∈S) :=
    fun pair=>disjoint_left.mp h pair.2 (shifted.mpr (by simpa using pair.1))
  have noCross (S T : Finset I) (h : Disjoint (shift S 2) T) (i : I) :
      ¬ (i∈S ∧ i+2∈T) :=
    fun pair=>disjoint_left.mp h (shifted.mpr (by simpa using pair.1)) pair.2
  have localBound (i : I) :
      5*(m A i + m B i) + pay i ≤ 3 + 2*m E i + pay (i+1) := by
    have one : (i+1)+1=i+2 := by rw [add_assoc,show (1:I)+1=2 by decide]
    have two : (i+1)+2=i+3 := by rw [add_assoc,show (1:I)+2=3 by decide]
    have three : (i+2)+1=i+3 := by rw [add_assoc,show (2:I)+1=3 by decide]
    have step := local_price (a i) (b i) (a (i+1)) (b (i+1)) (a (i+2)) (b (i+2)) (a (i+3)) (b (i+3))
    simp only [a,b,decide_eq_true_eq] at step
    have count := step (noAdj A ha i) (noAdj B hb i)
      (by simpa only [one] using noAdj A ha (i+1)) (by simpa only [one] using noAdj B hb (i+1))
      (by simpa only [three] using noAdj A ha (i+2)) (by simpa only [three] using noAdj B hb (i+2))
      (noCross A B ab i) (noCross B A ba i)
      (by simpa only [two] using noCross A B ab (i+1)) (by simpa only [two] using noCross B A ba (i+1))
    simpa only [pay,one,two,a,b,m,E,exchangeable,mem_union,mem_inter,shifted,sub_neg_eq_add] using count
  have cancel : (∑ i, pay (i+1)) = ∑ i, pay i := Equiv.sum_comp (Equiv.addRight (1:I)) pay
  have count (S : Finset I) : ∑ i,m S i=S.card := by
    dsimp only [m]
    rw [←Finset.sum_filter]
    simp
  have total := sum_le_sum (s:=Finset.univ) (fun i _=>localBound i)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,sum_add_distrib,
    count A,count B,count E,cancel,sum_const_nat (fun _ _=>rfl),card_univ,ZMod.card] at total
  unfold E at total
  omega

#print axioms exchange_bound

theorem low_sum_cap {A B : Finset I} {deg : I→Nat}
    (ha : Disjoint A (shift A 1)) (hb : Disjoint B (shift B 1))
    (ab : Disjoint (shift A 2) B) (ba : Disjoint (shift B 2) A)
    (mass : A.card+B.card=16)
    (general : ∀ i, deg (i+1)+deg (i+2)≤21)
    (cheap : ∀ i ∈ exchangeable A B, deg (i+1)+deg (i+2)≤18) :
    2*((∑ i, deg i)+18)≤406 := by
  classical
  let S := exchangeable A B
  have c : 12≤S.card := by
    have key := exchange_bound ha hb ab ba
    change 5*(A.card+B.card)≤57+2*S.card at key
    omega
  let f : I→Nat := fun i=>deg (i+1)+deg (i+2)
  have low : ∑ i ∈ S, f i ≤ S.card * 18 := by
    calc
      ∑ i ∈ S, f i ≤ ∑ _ ∈ S, 18 := sum_le_sum cheap
      _ = _ := sum_const_nat (fun _ _=>rfl)
  have high : ∑ i ∈ Sᶜ, f i ≤ (19-S.card)*21 := by
    calc
      ∑ i ∈ Sᶜ, f i ≤ ∑ _ ∈ Sᶜ, 21 := sum_le_sum (fun i _=>general i)
      _ = _ := by rw [sum_const_nat (fun _ _=>rfl),card_compl,ZMod.card]
  have part := sum_sdiff (f:=f) (subset_univ S)
  rw [show (Finset.univ \ S) = Sᶜ from rfl] at part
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
  rw [total] at part
  have := card_bound S
  omega

#print axioms card_exchangeable
#print axioms low_sum_cap

end Erdos556External.TeamC20PairCount
