module
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-! Private Erdős #556 collaboration under Christian Hissibini.
Generalize the team's C72 predecessor count to long even rims, to
treat the bottom-degree-sum case of the Hamiltonian problem. -/
namespace Erdos556External.NearQuarterLowPair

open Finset
open scoped BigOperators

variable {rim : Nat} [NeZero rim]

def shift (S : Finset (ZMod rim)) (k : (ZMod rim)) : Finset (ZMod rim) :=
  S.map (Equiv.addRight k).toEmbedding

omit [NeZero rim] in
theorem shifted {S : Finset (ZMod rim)} {k x : (ZMod rim)} : x ∈ shift S k ↔ x-k ∈ S := by
  simp only [shift,mem_map,Equiv.toEmbedding_apply]
  change (∃ y∈S, y+k=x) ↔ _
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨x-k, hx, sub_add_cancel _ _⟩

omit [NeZero rim] in
@[simp] theorem shift_card (S : Finset (ZMod rim)) (k : (ZMod rim)) : (shift S k).card = S.card :=
  card_map _

omit [NeZero rim] in
@[simp] theorem shift_zero (S : Finset (ZMod rim)) : shift S 0 = S := by
  ext x
  simp [shifted]

omit [NeZero rim] in
theorem shift_add (S : Finset (ZMod rim)) (j k : (ZMod rim)) : shift (shift S j) k = shift S (j+k) := by
  ext x
  simp [shifted, sub_sub, add_comm]

omit [NeZero rim] in
theorem disjoint_shift {S T : Finset (ZMod rim)} (h : Disjoint S T) (k : (ZMod rim)) :
    Disjoint (shift S k) (shift T k) := by
  rw [disjoint_left] at ⊢ h
  exact fun _ x y => h (shifted.mp x) (shifted.mp y)

theorem card_bound (S : Finset (ZMod rim)) : S.card ≤ rim := by
  simpa [ZMod.card] using card_le_univ S

theorem card_independent {S : Finset (ZMod rim)} (h : Disjoint S (shift S 1)) :
    2*S.card≤rim := by
  have b := card_bound (S ∪ shift S 1)
  rw [card_union_of_disjoint h, shift_card] at b
  omega

theorem card_inter_le_by_neighbor {S T : Finset (ZMod rim)}
    (hs : Disjoint S (shift S 1)) (hb : Disjoint (shift S 2) T) :
    (S ∩ T).card + 2*S.card ≤ rim := by
  have disj := disjoint_shift hs 1
  rw [shift_add, show (1: (ZMod rim))+1=2 by norm_num] at disj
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

theorem card_shift_inter {S T : Finset (ZMod rim)} (hs : Disjoint S (shift S 1))
    (hb : Disjoint (shift S 2) T) :
    2*S.card+T.card ≤ rim + (S ∩ shift T (-3)).card := by
  have adj := disjoint_shift hs 2
  rw [shift_add, show (1: (ZMod rim))+2=3 by norm_num] at adj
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

def exchangeable (A B : Finset (ZMod rim)) : Finset (ZMod rim) :=
  (A ∩ shift B (-3)) ∪ (B ∩ shift A (-3))

theorem card_exchangeable {A B : Finset (ZMod rim)}
    (ha : Disjoint A (shift A 1)) (hb : Disjoint B (shift B 1))
    (ab : Disjoint (shift A 2) B) (ba : Disjoint (shift B 2) A) :
    3*(A.card+B.card)+2*A.card ≤ 3*rim + (exchangeable A B).card := by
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

theorem low_sum_cap {A B : Finset (ZMod rim)} {deg : ZMod rim → Nat}
    (large : 15 ≤ rim)
    (ha : Disjoint A (shift A 1)) (hb : Disjoint B (shift B 1))
    (ab : Disjoint (shift A 2) B) (ba : Disjoint (shift B 2) A)
    (mass : A.card + B.card = rim - 3)
    (general : ∀ i, deg (i+1) + deg (i+2) ≤ rim + 2)
    (cheap : ∀ i ∈ exchangeable A B, deg (i+1) + deg (i+2) ≤ rim - 1) :
    2*((∑ i, deg i) + (rim-1)) ≤ rim*(rim-1) + 2*rim + 43 := by
  classical
  let S := exchangeable A B
  have b := card_independent hb
  have c : rim - 15 ≤ S.card := by
    have paid := card_exchangeable ha hb ab ba
    change 3*(A.card+B.card)+2*A.card ≤ 3*rim+S.card at paid
    omega
  let f : ZMod rim → Nat := fun i => deg (i+1) + deg (i+2)
  have low : ∑ i ∈ S, f i ≤ S.card * (rim-1) := by
    calc
      ∑ i ∈ S, f i ≤ ∑ _ ∈ S, (rim-1) := sum_le_sum cheap
      _ = _ := sum_const_nat (fun _ _ => rfl)
  have high : ∑ i ∈ Sᶜ, f i ≤ (rim-S.card)*(rim+2) := by
    calc
      ∑ i ∈ Sᶜ, f i ≤ ∑ _ ∈ Sᶜ, (rim+2) := sum_le_sum (fun i _ => general i)
      _ = _ := by rw [sum_const_nat (fun _ _ => rfl),card_compl,ZMod.card]
  have part := sum_sdiff (f := f) (subset_univ S)
  rw [show (Finset.univ \ S) = Sᶜ from rfl] at part
  have shift1 := Equiv.sum_comp (Equiv.addRight (1 : ZMod rim)) deg
  have shift2 := Equiv.sum_comp (Equiv.addRight (2 : ZMod rim)) deg
  have total : ∑ i, f i = 2*∑ i, deg i := by
    dsimp only [f]
    rw [sum_add_distrib]
    change (∑ i, deg (i+1)) + (∑ i, deg (i+2)) = _
    change (∑ i, deg (i+1)) = _ at shift1
    change (∑ i, deg (i+2)) = _ at shift2
    rw [shift1,shift2]
    omega
  rw [total] at part
  have fits := card_bound S
  have complement : S.card + (rim-S.card) = rim := by omega
  have combine : S.card*(rim-1)+(rim-S.card)*(rim+2) = rim*(rim-1)+3*(rim-S.card) := by
    have edge : rim+2 = (rim-1)+3 := by omega
    rw [edge, Nat.mul_add, ← Nat.add_assoc, ← Nat.add_mul, complement, Nat.mul_comm (rim-S.card) 3]
  have budget : 2*(∑ i, deg i) ≤ rim*(rim-1)+3*(rim-S.card) :=
    (le_of_eq part.symm).trans ((Nat.add_le_add high low).trans
      (by rw [Nat.add_comm, combine]))
  omega

theorem low_sum_incompatible {A B : Finset (ZMod rim)} {deg : ZMod rim → Nat} {edges : Nat}
    (large : 38 ≤ rim)
    (ha : Disjoint A (shift A 1)) (hb : Disjoint B (shift B 1))
    (ab : Disjoint (shift A 2) B) (ba : Disjoint (shift B 2) A)
    (mass : A.card + B.card = rim - 3)
    (general : ∀ i, deg (i+1) + deg (i+2) ≤ rim + 2)
    (cheap : ∀ i ∈ exchangeable A B, deg (i+1) + deg (i+2) ≤ rim - 1)
    (tally : 4*edges = 2*((∑ i, deg i) + (rim-1)))
    (dense : (rim+1)*(rim+1)+4 < 4*edges) : False := by
  have bound := low_sum_cap (by omega : 15 ≤ rim) ha hb ab ba mass general cheap
  have factored : rim*(rim-1)+rim = rim*rim := by
    rw [← Nat.mul_succ]
    change rim * (rim - 1 + 1) = rim * rim
    have previous : rim - 1 + 1 = rim := by omega
    rw [previous]
  have expanded : (rim+1)*(rim+1) = rim*rim+2*rim+1 := by ring
  omega

#print axioms card_exchangeable
#print axioms low_sum_cap
#print axioms low_sum_incompatible

end Erdos556External.NearQuarterLowPair
