module
import all NearQuarterRimContacts
import Mathlib.Tactic.Ring
namespace Erdos556External.Odd19Sharp
open NearQuarterLowPair NearQuarterRimContacts Finset RamseyC12 C12RostaFrame C12ShortCircumference
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {rim : Nat} [NeZero rim]

theorem sharp {A B : Finset (ZMod rim)} (large : 18 ≤ rim) (parity : rim%2=0)
    (ha : Disjoint A (shift A 1)) (hb : Disjoint B (shift B 1))
    (ab : Disjoint (shift A 2) B) (ba : Disjoint (shift B 2) A)
    (mass : A.card+B.card=rim-3) :
    rim - 9 ≤ (exchangeable A B).card := by
  classical
  have caps : (A ∩ B).card ≤ 2 := by
    have first := card_inter_le_by_neighbor ha ab
    have second := card_inter_le_by_neighbor hb ba
    rw [inter_comm B A] at second
    omega
  have holes : ((A ∪ B)ᶜ).card ≤ 5 := by
    rw [card_compl,ZMod.card]
    have := card_union_add_card_inter A B
    omega
  have free (u : ZMod rim) (a : u ∈ A) (b : u ∈ B) :
      u-2 ∈ (A ∪ B)ᶜ ∧ u-1 ∈ (A ∪ B)ᶜ ∧ u+1 ∈ (A ∪ B)ᶜ ∧ u+2 ∈ (A ∪ B)ᶜ := by
    simp only [mem_compl,mem_union,not_or]
    refine ⟨⟨fun h=>disjoint_left.mp ab (shifted.mpr h) b,fun h=>disjoint_left.mp ba (shifted.mpr h) a⟩,
      ⟨fun h=>disjoint_left.mp ha a (shifted.mpr h),fun h=>disjoint_left.mp hb b (shifted.mpr h)⟩,
      ⟨fun h=>disjoint_left.mp ha h (shifted.mpr (by simpa using a)),
       fun h=>disjoint_left.mp hb h (shifted.mpr (by simpa using b))⟩,
      ⟨fun h=>disjoint_left.mp ba (shifted.mpr (by simpa using b)) h,
       fun h=>disjoint_left.mp ab (shifted.mpr (by simpa using a)) h⟩⟩
  have sep : Disjoint (A ∩ shift B (-3)) (B ∩ shift A (-3)) := by
    rw [disjoint_left]
    intro u hu hv
    obtain ⟨a,b'⟩ := mem_inter.mp hu
    obtain ⟨b,a'⟩ := mem_inter.mp hv
    obtain ⟨h1,h2,h3,h4⟩ := free u a b
    obtain ⟨_,_,h5,h6⟩ := free (u+3) (by simpa using shifted.mp a') (by simpa using shifted.mp b')
    let I : Finset Nat := {0,1,3,4,6,7}
    let pos (x : Nat) : ZMod rim := u-2+x
    have inside : I.image pos ⊆ (A ∪ B)ᶜ := by
      intro v hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      simp only [I,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold pos
      · simpa only [Nat.cast_zero,add_zero] using h1
      · convert h2 using 1 <;> norm_num <;> ring
      · convert h3 using 1 <;> norm_num <;> ring
      · convert h4 using 1 <;> norm_num <;> ring
      · convert h5 using 1 <;> norm_num <;> ring
      · convert h6 using 1 <;> norm_num <;> ring
    have small (x : Nat) (hx : x ∈ I) : x<rim := by
      simp only [I,mem_insert,mem_singleton] at hx
      omega
    have inj : Set.InjOn pos ↑I := by
      intro x hx y hy h
      have eq : (x : ZMod rim) = (y : ZMod rim) := add_left_cancel h
      have vals := congrArg ZMod.val eq
      rwa [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (small x hx),Nat.mod_eq_of_lt (small y hy)] at vals
    have six := card_le_card inside
    rw [card_image_of_injOn inj,show I.card=6 by decide] at six
    omega
  unfold exchangeable
  rw [card_union_of_disjoint sep]
  have first := card_shift_inter ha ab
  have second := card_shift_inter hb ba
  omega

theorem sharp_cap {A B : Finset (ZMod rim)} {deg : ZMod rim → Nat}
    (large : 18 ≤ rim) (parity : rim%2=0)
    (ha : Disjoint A (shift A 1)) (hb : Disjoint B (shift B 1))
    (ab : Disjoint (shift A 2) B) (ba : Disjoint (shift B 2) A)
    (mass : A.card + B.card = rim - 3)
    (general : ∀ i, deg (i+1) + deg (i+2) ≤ rim + 2)
    (cheap : ∀ i ∈ exchangeable A B, deg (i+1) + deg (i+2) ≤ rim - 1) :
    2*((∑ i, deg i) + (rim-1)) ≤ rim*(rim-1) + 2*rim + 25 := by
  classical
  let S := exchangeable A B
  have c : rim - 9 ≤ S.card := sharp large parity ha hb ab ba mass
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

theorem sharp_incompatible {A B : Finset (ZMod rim)} {deg : ZMod rim → Nat} {edges : Nat}
    (large : 18 ≤ rim) (parity : rim%2=0)
    (ha : Disjoint A (shift A 1)) (hb : Disjoint B (shift B 1))
    (ab : Disjoint (shift A 2) B) (ba : Disjoint (shift B 2) A)
    (mass : A.card + B.card = rim - 3)
    (general : ∀ i, deg (i+1) + deg (i+2) ≤ rim + 2)
    (cheap : ∀ i ∈ exchangeable A B, deg (i+1) + deg (i+2) ≤ rim - 1)
    (tally : 4*edges = 2*((∑ i, deg i) + (rim-1)))
    (dense : (rim+1)*(rim+1)+4 < 4*edges) : False := by
  have bound := sharp_cap large parity ha hb ab ba mass general cheap
  have factored : rim*(rim-1)+rim = rim*rim := by
    rw [← Nat.mul_succ]
    change rim * (rim - 1 + 1) = rim * rim
    have previous : rim - 1 + 1 = rim := by omega
    rw [previous]
  have expanded : (rim+1)*(rim+1) = rim*rim+2*rim+1 := by ring
  obtain ⟨k,hk⟩ : ∃ k,rim=2*k := ⟨rim/2,by omega⟩
  have sq : rim*rim=4*(k*k) := by rw [hk];ring
  omega

theorem sharp_pair (large : 18 ≤ rim) (parity : rim%2=0) (G : Graph (rim+2)) (R : Rim G rim) (a b : Fin (rim+2))
    (diff : a ≠ b) (ao : a ∉ Set.range R.vertices) (bo : b ∉ Set.range R.vertices)
    (ab : (relation G).Adj a b) (avoid : ¬ G.ContainsCycle (rim+1))
    (weight : deg G a + deg G b = rim-1)
    (general : ∀ i, rimDeg G R (i+1)+rimDeg G R (i+2) ≤ rim+2)
    (cheap : ∀ i ∈ exchangeable (contacts G R a) (contacts G R b),
      rimDeg G R (i+1)+rimDeg G R (i+2) ≤ rim-1)
    (dense : (rim+1)*(rim+1)+4 < 4*G.edgeCount) : False := by
  have actual := edge_sum G R a b diff ao bo
  have card := weight_eq G R a b diff ao bo ab
  have mass : (contacts G R a).card+(contacts G R b).card = rim-3 := by omega
  have tally : 4*G.edgeCount = 2*((∑ i, rimDeg G R i) + (rim-1)) := by omega
  exact sharp_incompatible large parity (separated (by omega) G R a ao avoid)
    (separated (by omega) G R b bo avoid) (cross (by omega) G R a b diff ao bo ab avoid)
    (cross (by omega) G R b a diff.symm bo ao ((relation G).symmetric ab) avoid)
    mass general cheap tally dense

#print axioms sharp_pair
end Erdos556External.Odd19Sharp
