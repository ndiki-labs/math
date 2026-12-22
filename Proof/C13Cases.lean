module
import all C13PlansEarly
import all C13PlansMiddle
import all C13PlansLate

namespace Erdos556External.C13Plans
open C13Departure C13ThetaProof
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem group3_3 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+3≤3) (outside : ¬(3<q+2 ∧ 3+q+2≤12+3)) :
    Paid 3 q i 3 := by
  have len : q=11 := by omega
  have ind : i=0 := by omega
  rcases len with rfl <;> rcases ind with rfl
  · intro V inst δ G v board;exact X3_3_11_0 board

theorem group4_4 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+4≤4) (outside : ¬(4<q+2 ∧ 4+q+2≤12+4)) :
    Paid 4 q i 4 := by
  have len : q=11 := by omega
  have ind : i=0 := by omega
  rcases len with rfl <;> rcases ind with rfl
  · intro V inst δ G v board;exact X4_4_11_0 board

theorem group5_4 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+4≤5) (outside : ¬(4<q+2 ∧ 5+q+2≤12+4)) :
    Paid 5 q i 4 := by
  have len : q=10 ∨ q=11 := by omega
  have ind : i=0 := by omega
  rcases len with rfl|rfl <;> rcases ind with rfl
  · intro V inst δ G v board;exact X5_4_10_0 board
  · intro V inst δ G v board;exact X5_4_11_0 board

theorem group6_4 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+4≤6) (outside : ¬(4<q+2 ∧ 6+q+2≤12+4)) :
    Paid 6 q i 4 := by
  have len : q=9 ∨ q=10 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 := by omega
  rcases len with rfl|rfl|rfl <;> rcases ind with rfl|rfl
  · intro V inst δ G v board;exact X6_4_9_0 board
  · intro V inst δ G v board;exact X6_4_9_1 board
  · intro V inst δ G v board;exact X6_4_10_0 board
  · intro V inst δ G v board;exact X6_4_10_1 board
  · intro V inst δ G v board;exact X6_4_11_0 board
  · intro V inst δ G v board;exact X6_4_11_1 board

theorem group7_4 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+4≤7) (outside : ¬(4<q+2 ∧ 7+q+2≤12+4)) :
    Paid 7 q i 4 := by
  have len : q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 := by omega
  rcases len with rfl|rfl|rfl|rfl <;> rcases ind with rfl|rfl
  · intro V inst δ G v board;exact X7_4_8_0 board
  · intro V inst δ G v board;exact X7_4_8_1 board
  · intro V inst δ G v board;exact X7_4_9_0 board
  · intro V inst δ G v board;exact X7_4_9_1 board
  · intro V inst δ G v board;exact X7_4_10_0 board
  · intro V inst δ G v board;exact X7_4_10_1 board
  · intro V inst δ G v board;exact X7_4_11_0 board
  · intro V inst δ G v board;exact X7_4_11_1 board

theorem group8_5 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+5≤8) (outside : ¬(5<q+2 ∧ 8+q+2≤12+5)) :
    Paid 8 q i 5 := by
  have len : q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 := by omega
  rcases len with rfl|rfl|rfl|rfl <;> rcases ind with rfl|rfl
  · intro V inst δ G v board;exact X8_5_8_0 board
  · intro V inst δ G v board;exact X8_5_8_1 board
  · intro V inst δ G v board;exact X8_5_9_0 board
  · intro V inst δ G v board;exact X8_5_9_1 board
  · intro V inst δ G v board;exact X8_5_10_0 board
  · intro V inst δ G v board;exact X8_5_10_1 board
  · intro V inst δ G v board;exact X8_5_11_0 board
  · intro V inst δ G v board;exact X8_5_11_1 board

theorem group9_5 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+5≤9) (outside : ¬(5<q+2 ∧ 9+q+2≤12+5)) :
    Paid 9 q i 5 := by
  have len : q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases len with rfl|rfl|rfl|rfl|rfl <;> rcases ind with rfl|rfl|rfl
  · intro V inst δ G v board;exact X9_5_7_0 board
  · intro V inst δ G v board;exact X9_5_7_1 board
  · intro V inst δ G v board;exact X9_5_7_2 board
  · intro V inst δ G v board;exact X9_5_8_0 board
  · intro V inst δ G v board;exact X9_5_8_1 board
  · intro V inst δ G v board;exact X9_5_8_2 board
  · intro V inst δ G v board;exact X9_5_9_0 board
  · intro V inst δ G v board;exact X9_5_9_1 board
  · intro V inst δ G v board;exact X9_5_9_2 board
  · intro V inst δ G v board;exact X9_5_10_0 board
  · intro V inst δ G v board;exact X9_5_10_1 board
  · intro V inst δ G v board;exact X9_5_10_2 board
  · intro V inst δ G v board;exact X9_5_11_0 board
  · intro V inst δ G v board;exact X9_5_11_1 board
  · intro V inst δ G v board;exact X9_5_11_2 board

theorem group10_4 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+4≤10) (outside : ¬(4<q+2 ∧ 10+q+2≤12+4)) :
    Paid 10 q i 4 := by
  have len : q=5 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ind with rfl|rfl|rfl|rfl
  · intro V inst δ G v board;exact X10_4_5_0 board
  · intro V inst δ G v board;exact X10_4_5_1 board
  · intro V inst δ G v board;exact X10_4_5_2 board
  · intro V inst δ G v board;exact X10_4_5_3 board
  · intro V inst δ G v board;exact X10_4_6_0 board
  · intro V inst δ G v board;exact X10_4_6_1 board
  · intro V inst δ G v board;exact X10_4_6_2 board
  · intro V inst δ G v board;exact X10_4_6_3 board
  · intro V inst δ G v board;exact X10_4_7_0 board
  · intro V inst δ G v board;exact X10_4_7_1 board
  · intro V inst δ G v board;exact X10_4_7_2 board
  · intro V inst δ G v board;exact X10_4_7_3 board
  · intro V inst δ G v board;exact X10_4_8_0 board
  · intro V inst δ G v board;exact X10_4_8_1 board
  · intro V inst δ G v board;exact X10_4_8_2 board
  · intro V inst δ G v board;exact X10_4_8_3 board
  · intro V inst δ G v board;exact X10_4_9_0 board
  · intro V inst δ G v board;exact X10_4_9_1 board
  · intro V inst δ G v board;exact X10_4_9_2 board
  · intro V inst δ G v board;exact X10_4_9_3 board
  · intro V inst δ G v board;exact X10_4_10_0 board
  · intro V inst δ G v board;exact X10_4_10_1 board
  · intro V inst δ G v board;exact X10_4_10_2 board
  · intro V inst δ G v board;exact X10_4_10_3 board
  · intro V inst δ G v board;exact X10_4_11_0 board
  · intro V inst δ G v board;exact X10_4_11_1 board
  · intro V inst δ G v board;exact X10_4_11_2 board
  · intro V inst δ G v board;exact X10_4_11_3 board

theorem group10_7 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+7≤10) (outside : ¬(7<q+2 ∧ 10+q+2≤12+7)) :
    Paid 10 q i 7 := by
  have len : q=4 ∨ q=5 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 := by omega
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ind with rfl|rfl
  · intro V inst δ G v board;exact X10_7_4_0 board
  · intro V inst δ G v board;exact X10_7_4_1 board
  · intro V inst δ G v board;exact X10_7_5_0 board
  · intro V inst δ G v board;exact X10_7_5_1 board
  · intro V inst δ G v board;exact X10_7_8_0 board
  · intro V inst δ G v board;exact X10_7_8_1 board
  · intro V inst δ G v board;exact X10_7_9_0 board
  · intro V inst δ G v board;exact X10_7_9_1 board
  · intro V inst δ G v board;exact X10_7_10_0 board
  · intro V inst δ G v board;exact X10_7_10_1 board
  · intro V inst δ G v board;exact X10_7_11_0 board
  · intro V inst δ G v board;exact X10_7_11_1 board

theorem catalogue {p q i g : Nat} (gap : Gap p i (i+g)) (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+g≤p) (outside : ¬(g<q+2 ∧ p+q+2≤12+g)) :
    Paid p q i g := by
  unfold Gap at gap
  have shape : (p=3 ∧ g=3) ∨ (p=4 ∧ g=4) ∨ (p=5 ∧ g=4) ∨ (p=6 ∧ g=4) ∨ (p=7 ∧ g=4) ∨ (p=8 ∧ g=5) ∨ (p=9 ∧ g=5) ∨ (p=10 ∧ g=4) ∨ (p=10 ∧ g=7) := by omega
  rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · intro V inst δ G v board;exact group3_3 lo hi idx outside board
  · intro V inst δ G v board;exact group4_4 lo hi idx outside board
  · intro V inst δ G v board;exact group5_4 lo hi idx outside board
  · intro V inst δ G v board;exact group6_4 lo hi idx outside board
  · intro V inst δ G v board;exact group7_4 lo hi idx outside board
  · intro V inst δ G v board;exact group8_5 lo hi idx outside board
  · intro V inst δ G v board;exact group9_5 lo hi idx outside board
  · intro V inst δ G v board;exact group10_4 lo hi idx outside board
  · intro V inst δ G v board;exact group10_7 lo hi idx outside board

#print axioms catalogue
end Erdos556External.C13Plans
