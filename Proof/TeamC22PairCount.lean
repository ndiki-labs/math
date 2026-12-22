module
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-! Private Erdős #556 collaboration under Christian Hissibini.
Degree count on the retained (cyclic) 21 vertices of a predecessor pair. -/
namespace Erdos556External.TeamC22PairCount

open Finset
open scoped BigOperators

abbrev I := ZMod 21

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

theorem card_bound (S : Finset I) : S.card ≤ 21 := by
  simpa [ZMod.card] using card_le_univ S

theorem card_independent {S : Finset I} (h : Disjoint S (shift S 1)) :
    S.card≤10 := by
  have b := card_bound (S ∪ shift S 1)
  rw [card_union_of_disjoint h, shift_card] at b
  omega

theorem card_inter_le_by_neighbor {S T : Finset I}
    (hs : Disjoint S (shift S 1)) (hb : Disjoint (shift S 2) T) :
    (S ∩ T).card + 2*S.card ≤ 21 := by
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
    2*S.card+T.card ≤ 21 + (S ∩ shift T (-3)).card := by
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
    3*(A.card+B.card)+2*A.card ≤ 63 + (exchangeable A B).card := by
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

private theorem common_contacts {A B : Finset I}
    (ha : Disjoint A (shift A 1))
    (ab : Disjoint (shift A 2) B) (ba : Disjoint (shift B 2) A)
    (size : A.card = 9) : (A ∩ B).card ≤ 2 := by
  classical
  let T := A ∩ B
  let H := (A ∪ shift A 1)ᶜ
  have hCard : H.card = 3 := by
    dsimp only [H]
    rw [card_compl, ZMod.card, card_union_of_disjoint ha, shift_card, size]
  have before (u : I) (hu : u ∈ T) : u - 1 ∈ H := by
    have h := mem_inter.mp hu
    rw [show H = (A ∪ shift A 1)ᶜ from rfl, mem_compl, mem_union]
    rintro (near | near)
    · have trans : u ∈ shift A 1 := shifted.mpr near
      exact disjoint_left.mp ha h.1 trans
    · have trans : u ∈ shift A 2 := shifted.mpr (by
        have hnear := shifted.mp near
        rwa [sub_sub, show (1:I)+1=2 by decide] at hnear)
      exact disjoint_left.mp ab trans h.2
  have after (u : I) (hu : u ∈ T) : u + 2 ∈ H := by
    have h := mem_inter.mp hu
    rw [show H = (A ∪ shift A 1)ᶜ from rfl, mem_compl, mem_union]
    rintro (near | near)
    · have trans : u+2 ∈ shift B 2 := shifted.mpr (by simpa using h.2)
      exact disjoint_left.mp ba trans near
    · have back : u + 1 ∈ A := by
        have back := shifted.mp near
        rwa [add_sub_assoc, show (2:I)-1=1 by decide] at back
      have trans : u+1 ∈ shift A 1 := shifted.mpr (by simpa using h.1)
      exact disjoint_left.mp ha back trans
  have subset : shift T (-1) ⊆ H := by
    intro v hv
    have h := before (v - (-1)) (shifted.mp hv)
    simpa only [sub_neg_eq_add, add_sub_cancel_right] using h
  change T.card ≤ 2
  by_contra! large
  have same : shift T (-1) = H := eq_of_subset_of_card_le subset (by
    rw [shift_card, hCard]
    omega)
  have next (u : I) (hu : u ∈ T) : u+3 ∈ T := by
    have m := after u hu
    rw [←same] at m
    have h := shifted.mp m
    simpa only [sub_neg_eq_add, add_assoc, show (2:I)+1=3 by decide] using h
  obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0<T.card)
  have h3 := next u hu
  have h6 : u+6 ∈ T := by
    have h := next (u+3) h3
    rwa [add_assoc, show (3:I)+3=6 by decide] at h
  have h9 : u+9 ∈ T := by
    have h := next (u+6) h6
    rwa [add_assoc, show (6:I)+3=9 by decide] at h
  have points : shift {0,3,6,9} u ⊆ T := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hv
    change x+u ∈ T
    rw [add_comm]
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · simpa using hu
    · exact h3
    · exact h6
    · exact h9
  have high := card_le_card subset
  have exceeds := card_le_card points
  rw [shift_card, hCard] at high
  rw [shift_card, show ({0,3,6,9} : Finset I).card = 4 by decide] at exceeds
  omega

theorem low_sum_cap {A B : Finset I} {deg : I→Nat}
    (ha : Disjoint A (shift A 1)) (hb : Disjoint B (shift B 1))
    (ab : Disjoint (shift A 2) B) (ba : Disjoint (shift B 2) A)
    (mass : A.card+B.card=18)
    (general : ∀ i, deg (i+1)+deg (i+2)≤23)
    (cheap : ∀ i ∈ exchangeable A B, deg (i+1)+deg (i+2)≤20) :
    2*((∑ i, deg i)+20)≤490 := by
  classical
  let S := exchangeable A B
  have c : 11≤S.card := by
    have forward := card_exchangeable ha hb ab ba
    have backward := card_exchangeable hb ha ba ab
    have swap : exchangeable B A=S := by
      unfold S exchangeable
      exact union_comm _ _
    rw [swap] at backward
    change 3*(A.card+B.card)+2*A.card≤63+S.card at forward
    by_cases balanced : A.card = 9
    · have shared := common_contacts ha ab ba balanced
      have p := card_shift_inter ha ab
      have q := card_shift_inter hb ba
      have count := card_union_add_card_inter (A ∩ shift B (-3)) (B ∩ shift A (-3))
      have covered : (A ∩ shift B (-3)) ∩ (B ∩ shift A (-3)) ⊆ A ∩ B := by
        intro x hx
        simp only [mem_inter] at hx ⊢
        exact ⟨hx.1.1,hx.2.1⟩
      have bound : ((A ∩ shift B (-3)) ∩ (B ∩ shift A (-3))).card≤1 := by
        by_contra! two
        have all : (A ∩ shift B (-3)) ∩ (B ∩ shift A (-3)) = A ∩ B :=
          eq_of_subset_of_card_le covered (by omega)
        have step (u : I) (member : u∈A∩B) : u+3∈A∩B := by
          have atBoth := all.symm ▸ member
          have left := (mem_inter.mp (mem_inter.mp atBoth).1).2
          have right := (mem_inter.mp (mem_inter.mp atBoth).2).2
          exact mem_inter.mpr ⟨by simpa only [sub_neg_eq_add] using shifted.mp right,
            by simpa only [sub_neg_eq_add] using shifted.mp left⟩
        have atLeast : 1<(A∩B).card := all ▸ two
        obtain ⟨u,hu⟩ := card_pos.mp (show 0<(A∩B).card by omega)
        have h3 := step u hu
        have h6 := step (u+3) h3
        rw [add_assoc,show (3:I)+3=6 by decide] at h6
        have enough : shift ({0,3,6} : Finset I) u ⊆ A∩B := by
          intro v member
          obtain ⟨i,atI,rfl⟩ := mem_map.mp member
          change i+u∈A∩B
          rw [add_comm]
          simp only [mem_insert,mem_singleton] at atI
          rcases atI with rfl|rfl|rfl
          · simpa using hu
          · exact h3
          exact h6
        have impossible := card_le_card enough
        rw [shift_card,show ({0,3,6} : Finset I).card=3 by decide] at impossible
        omega
      change S.card + _ = _ at count
      omega
    · omega
  let f : I→Nat := fun i=>deg (i+1)+deg (i+2)
  have low : ∑ i ∈ S, f i ≤ S.card * 20 := by
    calc
      ∑ i ∈ S, f i ≤ ∑ _ ∈ S, 20 := sum_le_sum cheap
      _ = _ := sum_const_nat (fun _ _=>rfl)
  have high : ∑ i ∈ Sᶜ, f i ≤ (21-S.card)*23 := by
    calc
      ∑ i ∈ Sᶜ, f i ≤ ∑ _ ∈ Sᶜ, 23 := sum_le_sum (fun i _=>general i)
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

end Erdos556External.TeamC22PairCount
