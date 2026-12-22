module
import all C15Departure
import all C15PlansBook0
import all C15PlansBook1
import all C15PlansBook2
import all C15PlansBook3
import all C15PlansBook4
import all C15PlansBookFinal

namespace Erdos556External.C15Plans
open C15Departure C15ThetaProof
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

theorem group6_4 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+4≤6) (outside : ¬(4<q+2 ∧ 6+q+2≤14+4)) :
    Paid 6 q i 4 := by
  have len : q=11 := by omega
  have ind : i=0 ∨ i=1 := by omega
  rcases len with rfl <;> rcases ind with rfl|rfl
  · intro V inst δ G v board;exact X6_4_11_0 board
  · intro V inst δ G v board;exact X6_4_11_1 board

theorem group7_4 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+4≤7) (outside : ¬(4<q+2 ∧ 7+q+2≤14+4)) :
    Paid 7 q i 4 := by
  have len : q=10 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 := by omega
  rcases len with rfl|rfl <;> rcases ind with rfl|rfl
  · intro V inst δ G v board;exact X7_4_10_0 board
  · intro V inst δ G v board;exact X7_4_10_1 board
  · intro V inst δ G v board;exact X7_4_11_0 board
  · intro V inst δ G v board;exact X7_4_11_1 board

theorem group8_5 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+5≤8) (outside : ¬(5<q+2 ∧ 8+q+2≤14+5)) :
    Paid 8 q i 5 := by
  have len : q=10 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 := by omega
  rcases len with rfl|rfl <;> rcases ind with rfl|rfl
  · intro V inst δ G v board;exact X8_5_10_0 board
  · intro V inst δ G v board;exact X8_5_10_1 board
  · intro V inst δ G v board;exact X8_5_11_0 board
  · intro V inst δ G v board;exact X8_5_11_1 board

theorem group9_5 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+5≤9) (outside : ¬(5<q+2 ∧ 9+q+2≤14+5)) :
    Paid 9 q i 5 := by
  have len : q=9 ∨ q=10 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases len with rfl|rfl|rfl <;> rcases ind with rfl|rfl|rfl
  · intro V inst δ G v board;exact X9_5_9_0 board
  · intro V inst δ G v board;exact X9_5_9_1 board
  · intro V inst δ G v board;exact X9_5_9_2 board
  · intro V inst δ G v board;exact X9_5_10_0 board
  · intro V inst δ G v board;exact X9_5_10_1 board
  · intro V inst δ G v board;exact X9_5_10_2 board
  · intro V inst δ G v board;exact X9_5_11_0 board
  · intro V inst δ G v board;exact X9_5_11_1 board
  · intro V inst δ G v board;exact X9_5_11_2 board

theorem group10_2 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+2≤10) (outside : ¬(2<q+2 ∧ 10+q+2≤14+2)) :
    Paid 10 q i 2 := by
  have len : q=5 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ind with rfl|rfl|rfl|rfl|rfl
  · intro V inst δ G v board;exact X10_2_5_0 board
  · intro V inst δ G v board;exact X10_2_5_1 board
  · intro V inst δ G v board;exact X10_2_5_2 board
  · intro V inst δ G v board;exact X10_2_5_3 board
  · intro V inst δ G v board;exact X10_2_5_4 board
  · intro V inst δ G v board;exact X10_2_6_0 board
  · intro V inst δ G v board;exact X10_2_6_1 board
  · intro V inst δ G v board;exact X10_2_6_2 board
  · intro V inst δ G v board;exact X10_2_6_3 board
  · intro V inst δ G v board;exact X10_2_6_4 board
  · intro V inst δ G v board;exact X10_2_7_0 board
  · intro V inst δ G v board;exact X10_2_7_1 board
  · intro V inst δ G v board;exact X10_2_7_2 board
  · intro V inst δ G v board;exact X10_2_7_3 board
  · intro V inst δ G v board;exact X10_2_7_4 board
  · intro V inst δ G v board;exact X10_2_8_0 board
  · intro V inst δ G v board;exact X10_2_8_1 board
  · intro V inst δ G v board;exact X10_2_8_2 board
  · intro V inst δ G v board;exact X10_2_8_3 board
  · intro V inst δ G v board;exact X10_2_8_4 board
  · intro V inst δ G v board;exact X10_2_9_0 board
  · intro V inst δ G v board;exact X10_2_9_1 board
  · intro V inst δ G v board;exact X10_2_9_2 board
  · intro V inst δ G v board;exact X10_2_9_3 board
  · intro V inst δ G v board;exact X10_2_9_4 board
  · intro V inst δ G v board;exact X10_2_10_0 board
  · intro V inst δ G v board;exact X10_2_10_1 board
  · intro V inst δ G v board;exact X10_2_10_2 board
  · intro V inst δ G v board;exact X10_2_10_3 board
  · intro V inst δ G v board;exact X10_2_10_4 board
  · intro V inst δ G v board;exact X10_2_11_0 board
  · intro V inst δ G v board;exact X10_2_11_1 board
  · intro V inst δ G v board;exact X10_2_11_2 board
  · intro V inst δ G v board;exact X10_2_11_3 board
  · intro V inst δ G v board;exact X10_2_11_4 board

theorem group10_4 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+4≤10) (outside : ¬(4<q+2 ∧ 10+q+2≤14+4)) :
    Paid 10 q i 4 := by
  have len : q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases len with rfl|rfl|rfl|rfl|rfl <;> rcases ind with rfl|rfl|rfl|rfl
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

theorem group11_2 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+2≤11) (outside : ¬(2<q+2 ∧ 11+q+2≤14+2)) :
    Paid 11 q i 2 := by
  have len : q=4 ∨ q=5 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ind with rfl|rfl|rfl|rfl|rfl
  · intro V inst δ G v board;exact X11_2_4_0 board
  · intro V inst δ G v board;exact X11_2_4_1 board
  · intro V inst δ G v board;exact X11_2_4_2 board
  · intro V inst δ G v board;exact X11_2_4_3 board
  · intro V inst δ G v board;exact X11_2_4_4 board
  · intro V inst δ G v board;exact X11_2_5_0 board
  · intro V inst δ G v board;exact X11_2_5_1 board
  · intro V inst δ G v board;exact X11_2_5_2 board
  · intro V inst δ G v board;exact X11_2_5_3 board
  · intro V inst δ G v board;exact X11_2_5_4 board
  · intro V inst δ G v board;exact X11_2_6_0 board
  · intro V inst δ G v board;exact X11_2_6_1 board
  · intro V inst δ G v board;exact X11_2_6_2 board
  · intro V inst δ G v board;exact X11_2_6_3 board
  · intro V inst δ G v board;exact X11_2_6_4 board
  · intro V inst δ G v board;exact X11_2_7_0 board
  · intro V inst δ G v board;exact X11_2_7_1 board
  · intro V inst δ G v board;exact X11_2_7_2 board
  · intro V inst δ G v board;exact X11_2_7_3 board
  · intro V inst δ G v board;exact X11_2_7_4 board
  · intro V inst δ G v board;exact X11_2_8_0 board
  · intro V inst δ G v board;exact X11_2_8_1 board
  · intro V inst δ G v board;exact X11_2_8_2 board
  · intro V inst δ G v board;exact X11_2_8_3 board
  · intro V inst δ G v board;exact X11_2_8_4 board
  · intro V inst δ G v board;exact X11_2_9_0 board
  · intro V inst δ G v board;exact X11_2_9_1 board
  · intro V inst δ G v board;exact X11_2_9_2 board
  · intro V inst δ G v board;exact X11_2_9_3 board
  · intro V inst δ G v board;exact X11_2_9_4 board
  · intro V inst δ G v board;exact X11_2_10_0 board
  · intro V inst δ G v board;exact X11_2_10_1 board
  · intro V inst δ G v board;exact X11_2_10_2 board
  · intro V inst δ G v board;exact X11_2_10_3 board
  · intro V inst δ G v board;exact X11_2_10_4 board
  · intro V inst δ G v board;exact X11_2_11_0 board
  · intro V inst δ G v board;exact X11_2_11_1 board
  · intro V inst δ G v board;exact X11_2_11_2 board
  · intro V inst δ G v board;exact X11_2_11_3 board
  · intro V inst δ G v board;exact X11_2_11_4 board

theorem group11_4 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+4≤11) (outside : ¬(4<q+2 ∧ 11+q+2≤14+4)) :
    Paid 11 q i 4 := by
  have len : q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ind with rfl|rfl|rfl|rfl
  · intro V inst δ G v board;exact X11_4_6_0 board
  · intro V inst δ G v board;exact X11_4_6_1 board
  · intro V inst δ G v board;exact X11_4_6_2 board
  · intro V inst δ G v board;exact X11_4_6_3 board
  · intro V inst δ G v board;exact X11_4_7_0 board
  · intro V inst δ G v board;exact X11_4_7_1 board
  · intro V inst δ G v board;exact X11_4_7_2 board
  · intro V inst δ G v board;exact X11_4_7_3 board
  · intro V inst δ G v board;exact X11_4_8_0 board
  · intro V inst δ G v board;exact X11_4_8_1 board
  · intro V inst δ G v board;exact X11_4_8_2 board
  · intro V inst δ G v board;exact X11_4_8_3 board
  · intro V inst δ G v board;exact X11_4_9_0 board
  · intro V inst δ G v board;exact X11_4_9_1 board
  · intro V inst δ G v board;exact X11_4_9_2 board
  · intro V inst δ G v board;exact X11_4_9_3 board
  · intro V inst δ G v board;exact X11_4_10_0 board
  · intro V inst δ G v board;exact X11_4_10_1 board
  · intro V inst δ G v board;exact X11_4_10_2 board
  · intro V inst δ G v board;exact X11_4_10_3 board
  · intro V inst δ G v board;exact X11_4_11_0 board
  · intro V inst δ G v board;exact X11_4_11_1 board
  · intro V inst δ G v board;exact X11_4_11_2 board
  · intro V inst δ G v board;exact X11_4_11_3 board

theorem group12_5 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+5≤12) (outside : ¬(5<q+2 ∧ 12+q+2≤14+5)) :
    Paid 12 q i 5 := by
  have len : q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ind with rfl|rfl|rfl|rfl
  · intro V inst δ G v board;exact X12_5_6_0 board
  · intro V inst δ G v board;exact X12_5_6_1 board
  · intro V inst δ G v board;exact X12_5_6_2 board
  · intro V inst δ G v board;exact X12_5_6_3 board
  · intro V inst δ G v board;exact X12_5_7_0 board
  · intro V inst δ G v board;exact X12_5_7_1 board
  · intro V inst δ G v board;exact X12_5_7_2 board
  · intro V inst δ G v board;exact X12_5_7_3 board
  · intro V inst δ G v board;exact X12_5_8_0 board
  · intro V inst δ G v board;exact X12_5_8_1 board
  · intro V inst δ G v board;exact X12_5_8_2 board
  · intro V inst δ G v board;exact X12_5_8_3 board
  · intro V inst δ G v board;exact X12_5_9_0 board
  · intro V inst δ G v board;exact X12_5_9_1 board
  · intro V inst δ G v board;exact X12_5_9_2 board
  · intro V inst δ G v board;exact X12_5_9_3 board
  · intro V inst δ G v board;exact X12_5_10_0 board
  · intro V inst δ G v board;exact X12_5_10_1 board
  · intro V inst δ G v board;exact X12_5_10_2 board
  · intro V inst δ G v board;exact X12_5_10_3 board
  · intro V inst δ G v board;exact X12_5_11_0 board
  · intro V inst δ G v board;exact X12_5_11_1 board
  · intro V inst δ G v board;exact X12_5_11_2 board
  · intro V inst δ G v board;exact X12_5_11_3 board

theorem group12_10 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+10≤12) (outside : ¬(10<q+2 ∧ 12+q+2≤14+10)) :
    Paid 12 q i 10 := by
  have len : q=4 ∨ q=5 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 := by omega
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ind with rfl|rfl
  · intro V inst δ G v board;exact X12_10_4_0 board
  · intro V inst δ G v board;exact X12_10_4_1 board
  · intro V inst δ G v board;exact X12_10_5_0 board
  · intro V inst δ G v board;exact X12_10_5_1 board
  · intro V inst δ G v board;exact X12_10_6_0 board
  · intro V inst δ G v board;exact X12_10_6_1 board
  · intro V inst δ G v board;exact X12_10_7_0 board
  · intro V inst δ G v board;exact X12_10_7_1 board
  · intro V inst δ G v board;exact X12_10_8_0 board
  · intro V inst δ G v board;exact X12_10_8_1 board
  · intro V inst δ G v board;exact X12_10_11_0 board
  · intro V inst δ G v board;exact X12_10_11_1 board

theorem catalogue {p q i g : Nat} (gap : Gap p i (i+g)) (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+g≤p) (outside : ¬(g<q+2 ∧ p+q+2≤14+g)) :
    Paid p q i g := by
  unfold Gap at gap
  have shape : p=6 ∨ p=7 ∨ p=8 ∨ p=9 ∨ p=10 ∨ p=11 ∨ p=12 := by omega
  rcases shape with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have step : g=4 := by omega
    rcases step with rfl
    · intro V inst δ G v board;exact group6_4 lo hi idx outside board
  · have step : g=4 := by omega
    rcases step with rfl
    · intro V inst δ G v board;exact group7_4 lo hi idx outside board
  · have step : g=5 := by omega
    rcases step with rfl
    · intro V inst δ G v board;exact group8_5 lo hi idx outside board
  · have step : g=5 := by omega
    rcases step with rfl
    · intro V inst δ G v board;exact group9_5 lo hi idx outside board
  · have step : g=2 ∨ g=4 := by omega
    rcases step with rfl|rfl
    · intro V inst δ G v board;exact group10_2 lo hi idx outside board
    · intro V inst δ G v board;exact group10_4 lo hi idx outside board
  · have step : g=2 ∨ g=4 := by omega
    rcases step with rfl|rfl
    · intro V inst δ G v board;exact group11_2 lo hi idx outside board
    · intro V inst δ G v board;exact group11_4 lo hi idx outside board
  · have step : g=5 ∨ g=10 := by omega
    rcases step with rfl|rfl
    · intro V inst δ G v board;exact group12_5 lo hi idx outside board
    · intro V inst δ G v board;exact group12_10 lo hi idx outside board

#print axioms catalogue
end Erdos556External.C15Plans
