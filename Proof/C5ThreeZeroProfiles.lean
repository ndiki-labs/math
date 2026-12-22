module
import all C5ExteriorSideCounts
import all C5ZeroEdgeAttachments

namespace Erdos556External.C5ThreeZeroProfiles

open RamseyC12 C12ShortCircumference C5NeighbourhoodReserve C5NeighbourhoodBudget
open scoped BigOperators
set_option autoImplicit false

def contacts {n : Nat} (G : Graph n) (v x : Fin n) : Finset (Fin n) :=
  (largeRows G v).filter (fun y => G.adj x y = true)

theorem count_contacts {n : Nat} (G : Graph n) (v x : Fin n) :
    G.degreeIn (largeRows G v).toList x = (contacts G v x).card :=
  C5NeighbourhoodEdges.degree_card G _ _

theorem count_cap {n : Nat} (G : Graph n) (v x : Fin n) :
    (contacts G v x).card ≤ (largeRows G v).card :=
  Finset.card_le_card (Finset.filter_subset _ _)

theorem at_most_one {n : Nat} (G : Graph n) (v : Fin n) (avoid : ¬ G.ContainsCycle 5)
    (iCap : (isolates G v).card ≤ 4)
    {a b : Fin n} (az : a ∈ zeroRows G v) (bz : b ∈ zeroRows G v) (ab : (relation G).Adj a b)
    (nonempty : (contacts G v b).Nonempty) : (contacts G v a).card ≤ 1 := by
  obtain ⟨y, hy⟩ := nonempty
  have all (x : Fin n) (hx : x ∈ contacts G v a) : x = y :=
    C5ZeroEdgeAttachments.coincides G v avoid az bz (Finset.mem_filter.mp hx).1
      (Finset.mem_filter.mp hy).1 ab (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 (by omega)
  exact Finset.card_le_one.mpr (fun x hx z hz => (all x hx).trans (all z hz).symm)

theorem cap_triangle {n : Nat} (G : Graph n) (v : Fin n) (avoid : ¬ G.ContainsCycle 5)
    (iCap : (isolates G v).card ≤ 4)
    {a b c : Fin n} (az : a ∈ zeroRows G v) (bz : b ∈ zeroRows G v) (cz : c ∈ zeroRows G v)
    (ab : (relation G).Adj a b) (ac : (relation G).Adj a c) (bc : (relation G).Adj b c) :
    (contacts G v a).card + (contacts G v b).card + (contacts G v c).card ≤
      max 3 (largeRows G v).card := by
  let H := relation G
  have wide (x y : Fin n) (xz : x ∈ zeroRows G v) (yz : y ∈ zeroRows G v)
      (xy : H.Adj x y) (big : 2 ≤ (contacts G v x).card) : (contacts G v y).card = 0 := by
    by_contra! notZero
    have cap := at_most_one G v avoid iCap xz yz xy
      (Finset.card_pos.mp (Nat.pos_of_ne_zero notZero))
    omega
  have width (x : Fin n) : (contacts G v x).card ≤ max 3 (largeRows G v).card :=
    (count_cap G v x).trans (Nat.le_max_right _ _)
  by_cases bigA : 2 ≤ (contacts G v a).card
  · rw [wide a b az bz ab bigA, wide a c az cz ac bigA]
    simpa using width a
  by_cases bigB : 2 ≤ (contacts G v b).card
  · rw [wide b a bz az (H.symmetric ab) bigB, wide b c bz cz bc bigB]
    simpa using width b
  by_cases bigC : 2 ≤ (contacts G v c).card
  · rw [wide c a cz az (H.symmetric ac) bigC, wide c b cz bz (H.symmetric bc) bigC]
    simpa using width c
  have base : 3 ≤ max 3 (largeRows G v).card := Nat.le_max_left _ _
  omega

theorem cap_path {n : Nat} (G : Graph n) (v : Fin n) (avoid : ¬ G.ContainsCycle 5)
    (iCap : (isolates G v).card ≤ 4) (tTwo : 2 ≤ (largeRows G v).card)
    {a b c : Fin n} (az : a ∈ zeroRows G v) (bz : b ∈ zeroRows G v) (cz : c ∈ zeroRows G v)
    (ab : (relation G).Adj a b) (bc : (relation G).Adj b c) :
    (contacts G v a).card + (contacts G v b).card + (contacts G v c).card ≤
      2 * (largeRows G v).card := by
  have ca := count_cap G v a
  have cb := count_cap G v b
  have cc := count_cap G v c
  by_cases bPos : (contacts G v b).Nonempty
  · have fewA := at_most_one G v avoid iCap az bz ab bPos
    have fewC := at_most_one G v avoid iCap cz bz ((relation G).symmetric bc) bPos
    omega
  · have empty : (contacts G v b).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp bPos)
    omega

theorem path_edge_cap {n : Nat} (G : Graph n) (a b c : Fin n)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (missing : ¬ (relation G).Adj a c) :
    G.edgeCountIn ({a, b, c} : Finset (Fin n)).toList ≤ 2 := by
  have list : (({a,b,c} : Finset (Fin n)).toList).Perm [a,b,c] := by
    refine List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by simp [ab, ac, bc]) |>.mpr ?_
    intro x
    simp
  rw [G.edgeCountIn_perm list]
  have zero : G.adj a c = false := Bool.eq_false_of_not_eq_true missing
  change ([b,c].countP (G.adj a)) + ([c].countP (G.adj b) + 0) ≤ 2
  cases h₁ : G.adj a b <;> cases h₂ : G.adj b c <;> simp [zero, h₁, h₂]

theorem three_sum {n : Nat} (G : Graph n) (v a b c : Fin n)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (∑ x ∈ ({a,b,c} : Finset (Fin n)), G.degreeIn (largeRows G v).toList x) =
      (contacts G v a).card + (contacts G v b).card + (contacts G v c).card := by
  rw [Finset.sum_insert (by simp [ab, ac]), Finset.sum_pair bc]
  simp only [count_contacts, Nat.add_assoc]

theorem small_t (i t q l a e : Nat) (iCap : i ≤ 4) (space : l+q+t = 6) (tOne : t ≤ 1)
    (aCap : a ≤ 7-i) (aSix : a ≤ 6) (eCap : e ≤ 20) : 7+a+e+l+2*q+i*t < 46 := by
  have cases : t = 0 ∨ t = 1 := by omega
  rcases cases with rfl | rfl <;> omega

theorem triangle_t (i t q l a e : Nat) (iCap : i ≤ 4) (space : l+q+t = 6) (tTwo : 2 ≤ t)
    (tFit : 2*(7-i)+3*t ≤ 24) (aCap : a ≤ 7-i) (eCap : e ≤ 20)
    (caseCap : e ≤ 3+l+max 3 t+3*(6-t)) : 7+a+e+l+2*q+i*t < 46 := by
  have split : t = 2 ∨ 3 ≤ t := by omega
  rcases split with rfl | big
  · have is : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases is with rfl | rfl | rfl | rfl | rfl <;> omega
  · rw [Nat.max_eq_right big] at caseCap
    have is : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases is with rfl | rfl | rfl | rfl | rfl <;> omega

theorem path_t (i t q l a e : Nat) (iCap : i ≤ 4) (space : l+q+t = 6) (tTwo : 2 ≤ t)
    (tFit : 2*(7-i)+3*t ≤ 24) (aCap : a ≤ 7-i) (eCap : e ≤ 20)
    (caseCap : e ≤ 2+l+2*t+3*(6-t)) (dense : 46 ≤ 7+a+e+l+2*q+i*t) :
    i = 4 ∧ 4 ≤ t := by
  have is : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases is with rfl | rfl | rfl | rfl | rfl <;> omega

end Erdos556External.C5ThreeZeroProfiles

#print axioms Erdos556External.C5ThreeZeroProfiles.cap_path
#print axioms Erdos556External.C5ThreeZeroProfiles.cap_triangle
#print axioms Erdos556External.C5ThreeZeroProfiles.path_t
