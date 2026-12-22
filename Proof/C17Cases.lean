module
import all C17Departure
import all C17PlansBook0
import all C17PlansBook1
import all C17PlansBook2
import all C17PlansBook3
import all C17PlansBook4
import all C17PlansBook5
import all C17PlansBook6
import all C17PlansBook7
import all C17PlansBookFinal

namespace Erdos556External.C17Plans
open C17Departure C17ThetaProof
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

theorem group9_5 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+5≤9) (outside : ¬(5<q+2 ∧ 9+q+2≤16+5)) :
    Paid 9 q i 5 := by
  have len : q=11 := by omega
  have ind : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases len with rfl <;> rcases ind with rfl|rfl|rfl
  · intro V inst δ G v board;exact X9_5_11_0 board
  · intro V inst δ G v board;exact X9_5_11_1 board
  · intro V inst δ G v board;exact X9_5_11_2 board

theorem group10_2 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+2≤10) (outside : ¬(2<q+2 ∧ 10+q+2≤16+2)) :
    Paid 10 q i 2 := by
  have len : q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases len with rfl|rfl|rfl|rfl|rfl <;> rcases ind with rfl|rfl|rfl|rfl|rfl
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
    (idx : 2*i+4≤10) (outside : ¬(4<q+2 ∧ 10+q+2≤16+4)) :
    Paid 10 q i 4 := by
  have len : q=9 ∨ q=10 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases len with rfl|rfl|rfl <;> rcases ind with rfl|rfl|rfl|rfl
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
    (idx : 2*i+2≤11) (outside : ¬(2<q+2 ∧ 11+q+2≤16+2)) :
    Paid 11 q i 2 := by
  have len : q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ind with rfl|rfl|rfl|rfl|rfl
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
    (idx : 2*i+4≤11) (outside : ¬(4<q+2 ∧ 11+q+2≤16+4)) :
    Paid 11 q i 4 := by
  have len : q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases len with rfl|rfl|rfl|rfl <;> rcases ind with rfl|rfl|rfl|rfl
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

theorem group12_3 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+3≤12) (outside : ¬(3<q+2 ∧ 12+q+2≤16+3)) :
    Paid 12 q i 3 := by
  have len : q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ind with rfl|rfl|rfl|rfl|rfl
  · intro V inst δ G v board;exact X12_3_6_0 board
  · intro V inst δ G v board;exact X12_3_6_1 board
  · intro V inst δ G v board;exact X12_3_6_2 board
  · intro V inst δ G v board;exact X12_3_6_3 board
  · intro V inst δ G v board;exact X12_3_6_4 board
  · intro V inst δ G v board;exact X12_3_7_0 board
  · intro V inst δ G v board;exact X12_3_7_1 board
  · intro V inst δ G v board;exact X12_3_7_2 board
  · intro V inst δ G v board;exact X12_3_7_3 board
  · intro V inst δ G v board;exact X12_3_7_4 board
  · intro V inst δ G v board;exact X12_3_8_0 board
  · intro V inst δ G v board;exact X12_3_8_1 board
  · intro V inst δ G v board;exact X12_3_8_2 board
  · intro V inst δ G v board;exact X12_3_8_3 board
  · intro V inst δ G v board;exact X12_3_8_4 board
  · intro V inst δ G v board;exact X12_3_9_0 board
  · intro V inst δ G v board;exact X12_3_9_1 board
  · intro V inst δ G v board;exact X12_3_9_2 board
  · intro V inst δ G v board;exact X12_3_9_3 board
  · intro V inst δ G v board;exact X12_3_9_4 board
  · intro V inst δ G v board;exact X12_3_10_0 board
  · intro V inst δ G v board;exact X12_3_10_1 board
  · intro V inst δ G v board;exact X12_3_10_2 board
  · intro V inst δ G v board;exact X12_3_10_3 board
  · intro V inst δ G v board;exact X12_3_10_4 board
  · intro V inst δ G v board;exact X12_3_11_0 board
  · intro V inst δ G v board;exact X12_3_11_1 board
  · intro V inst δ G v board;exact X12_3_11_2 board
  · intro V inst δ G v board;exact X12_3_11_3 board
  · intro V inst δ G v board;exact X12_3_11_4 board

theorem group12_6 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+6≤12) (outside : ¬(6<q+2 ∧ 12+q+2≤16+6)) :
    Paid 12 q i 6 := by
  have len : q=4 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases len with rfl|rfl|rfl|rfl <;> rcases ind with rfl|rfl|rfl|rfl
  · intro V inst δ G v board;exact X12_6_4_0 board
  · intro V inst δ G v board;exact X12_6_4_1 board
  · intro V inst δ G v board;exact X12_6_4_2 board
  · intro V inst δ G v board;exact X12_6_4_3 board
  · intro V inst δ G v board;exact X12_6_9_0 board
  · intro V inst δ G v board;exact X12_6_9_1 board
  · intro V inst δ G v board;exact X12_6_9_2 board
  · intro V inst δ G v board;exact X12_6_9_3 board
  · intro V inst δ G v board;exact X12_6_10_0 board
  · intro V inst δ G v board;exact X12_6_10_1 board
  · intro V inst δ G v board;exact X12_6_10_2 board
  · intro V inst δ G v board;exact X12_6_10_3 board
  · intro V inst δ G v board;exact X12_6_11_0 board
  · intro V inst δ G v board;exact X12_6_11_1 board
  · intro V inst δ G v board;exact X12_6_11_2 board
  · intro V inst δ G v board;exact X12_6_11_3 board

theorem group13_3 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+3≤13) (outside : ¬(3<q+2 ∧ 13+q+2≤16+3)) :
    Paid 13 q i 3 := by
  have len : q=5 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
  · intro V inst δ G v board;exact X13_3_5_0 board
  · intro V inst δ G v board;exact X13_3_5_1 board
  · intro V inst δ G v board;exact X13_3_5_2 board
  · intro V inst δ G v board;exact X13_3_5_3 board
  · intro V inst δ G v board;exact X13_3_5_4 board
  · intro V inst δ G v board;exact X13_3_5_5 board
  · intro V inst δ G v board;exact X13_3_6_0 board
  · intro V inst δ G v board;exact X13_3_6_1 board
  · intro V inst δ G v board;exact X13_3_6_2 board
  · intro V inst δ G v board;exact X13_3_6_3 board
  · intro V inst δ G v board;exact X13_3_6_4 board
  · intro V inst δ G v board;exact X13_3_6_5 board
  · intro V inst δ G v board;exact X13_3_7_0 board
  · intro V inst δ G v board;exact X13_3_7_1 board
  · intro V inst δ G v board;exact X13_3_7_2 board
  · intro V inst δ G v board;exact X13_3_7_3 board
  · intro V inst δ G v board;exact X13_3_7_4 board
  · intro V inst δ G v board;exact X13_3_7_5 board
  · intro V inst δ G v board;exact X13_3_8_0 board
  · intro V inst δ G v board;exact X13_3_8_1 board
  · intro V inst δ G v board;exact X13_3_8_2 board
  · intro V inst δ G v board;exact X13_3_8_3 board
  · intro V inst δ G v board;exact X13_3_8_4 board
  · intro V inst δ G v board;exact X13_3_8_5 board
  · intro V inst δ G v board;exact X13_3_9_0 board
  · intro V inst δ G v board;exact X13_3_9_1 board
  · intro V inst δ G v board;exact X13_3_9_2 board
  · intro V inst δ G v board;exact X13_3_9_3 board
  · intro V inst δ G v board;exact X13_3_9_4 board
  · intro V inst δ G v board;exact X13_3_9_5 board
  · intro V inst δ G v board;exact X13_3_10_0 board
  · intro V inst δ G v board;exact X13_3_10_1 board
  · intro V inst δ G v board;exact X13_3_10_2 board
  · intro V inst δ G v board;exact X13_3_10_3 board
  · intro V inst δ G v board;exact X13_3_10_4 board
  · intro V inst δ G v board;exact X13_3_10_5 board
  · intro V inst δ G v board;exact X13_3_11_0 board
  · intro V inst δ G v board;exact X13_3_11_1 board
  · intro V inst δ G v board;exact X13_3_11_2 board
  · intro V inst δ G v board;exact X13_3_11_3 board
  · intro V inst δ G v board;exact X13_3_11_4 board
  · intro V inst δ G v board;exact X13_3_11_5 board

theorem group13_6 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+6≤13) (outside : ¬(6<q+2 ∧ 13+q+2≤16+6)) :
    Paid 13 q i 6 := by
  have len : q=4 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases len with rfl|rfl|rfl|rfl|rfl <;> rcases ind with rfl|rfl|rfl|rfl
  · intro V inst δ G v board;exact X13_6_4_0 board
  · intro V inst δ G v board;exact X13_6_4_1 board
  · intro V inst δ G v board;exact X13_6_4_2 board
  · intro V inst δ G v board;exact X13_6_4_3 board
  · intro V inst δ G v board;exact X13_6_8_0 board
  · intro V inst δ G v board;exact X13_6_8_1 board
  · intro V inst δ G v board;exact X13_6_8_2 board
  · intro V inst δ G v board;exact X13_6_8_3 board
  · intro V inst δ G v board;exact X13_6_9_0 board
  · intro V inst δ G v board;exact X13_6_9_1 board
  · intro V inst δ G v board;exact X13_6_9_2 board
  · intro V inst δ G v board;exact X13_6_9_3 board
  · intro V inst δ G v board;exact X13_6_10_0 board
  · intro V inst δ G v board;exact X13_6_10_1 board
  · intro V inst δ G v board;exact X13_6_10_2 board
  · intro V inst δ G v board;exact X13_6_10_3 board
  · intro V inst δ G v board;exact X13_6_11_0 board
  · intro V inst δ G v board;exact X13_6_11_1 board
  · intro V inst δ G v board;exact X13_6_11_2 board
  · intro V inst δ G v board;exact X13_6_11_3 board

theorem group14_3 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+3≤14) (outside : ¬(3<q+2 ∧ 14+q+2≤16+3)) :
    Paid 14 q i 3 := by
  have len : q=4 ∨ q=5 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
  · intro V inst δ G v board;exact X14_3_4_0 board
  · intro V inst δ G v board;exact X14_3_4_1 board
  · intro V inst δ G v board;exact X14_3_4_2 board
  · intro V inst δ G v board;exact X14_3_4_3 board
  · intro V inst δ G v board;exact X14_3_4_4 board
  · intro V inst δ G v board;exact X14_3_4_5 board
  · intro V inst δ G v board;exact X14_3_5_0 board
  · intro V inst δ G v board;exact X14_3_5_1 board
  · intro V inst δ G v board;exact X14_3_5_2 board
  · intro V inst δ G v board;exact X14_3_5_3 board
  · intro V inst δ G v board;exact X14_3_5_4 board
  · intro V inst δ G v board;exact X14_3_5_5 board
  · intro V inst δ G v board;exact X14_3_6_0 board
  · intro V inst δ G v board;exact X14_3_6_1 board
  · intro V inst δ G v board;exact X14_3_6_2 board
  · intro V inst δ G v board;exact X14_3_6_3 board
  · intro V inst δ G v board;exact X14_3_6_4 board
  · intro V inst δ G v board;exact X14_3_6_5 board
  · intro V inst δ G v board;exact X14_3_7_0 board
  · intro V inst δ G v board;exact X14_3_7_1 board
  · intro V inst δ G v board;exact X14_3_7_2 board
  · intro V inst δ G v board;exact X14_3_7_3 board
  · intro V inst δ G v board;exact X14_3_7_4 board
  · intro V inst δ G v board;exact X14_3_7_5 board
  · intro V inst δ G v board;exact X14_3_8_0 board
  · intro V inst δ G v board;exact X14_3_8_1 board
  · intro V inst δ G v board;exact X14_3_8_2 board
  · intro V inst δ G v board;exact X14_3_8_3 board
  · intro V inst δ G v board;exact X14_3_8_4 board
  · intro V inst δ G v board;exact X14_3_8_5 board
  · intro V inst δ G v board;exact X14_3_9_0 board
  · intro V inst δ G v board;exact X14_3_9_1 board
  · intro V inst δ G v board;exact X14_3_9_2 board
  · intro V inst δ G v board;exact X14_3_9_3 board
  · intro V inst δ G v board;exact X14_3_9_4 board
  · intro V inst δ G v board;exact X14_3_9_5 board
  · intro V inst δ G v board;exact X14_3_10_0 board
  · intro V inst δ G v board;exact X14_3_10_1 board
  · intro V inst δ G v board;exact X14_3_10_2 board
  · intro V inst δ G v board;exact X14_3_10_3 board
  · intro V inst δ G v board;exact X14_3_10_4 board
  · intro V inst δ G v board;exact X14_3_10_5 board
  · intro V inst δ G v board;exact X14_3_11_0 board
  · intro V inst δ G v board;exact X14_3_11_1 board
  · intro V inst δ G v board;exact X14_3_11_2 board
  · intro V inst δ G v board;exact X14_3_11_3 board
  · intro V inst δ G v board;exact X14_3_11_4 board
  · intro V inst δ G v board;exact X14_3_11_5 board

theorem group14_6 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+6≤14) (outside : ¬(6<q+2 ∧ 14+q+2≤16+6)) :
    Paid 14 q i 6 := by
  have len : q=4 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ind with rfl|rfl|rfl|rfl|rfl
  · intro V inst δ G v board;exact X14_6_4_0 board
  · intro V inst δ G v board;exact X14_6_4_1 board
  · intro V inst δ G v board;exact X14_6_4_2 board
  · intro V inst δ G v board;exact X14_6_4_3 board
  · intro V inst δ G v board;exact X14_6_4_4 board
  · intro V inst δ G v board;exact X14_6_7_0 board
  · intro V inst δ G v board;exact X14_6_7_1 board
  · intro V inst δ G v board;exact X14_6_7_2 board
  · intro V inst δ G v board;exact X14_6_7_3 board
  · intro V inst δ G v board;exact X14_6_7_4 board
  · intro V inst δ G v board;exact X14_6_8_0 board
  · intro V inst δ G v board;exact X14_6_8_1 board
  · intro V inst δ G v board;exact X14_6_8_2 board
  · intro V inst δ G v board;exact X14_6_8_3 board
  · intro V inst δ G v board;exact X14_6_8_4 board
  · intro V inst δ G v board;exact X14_6_9_0 board
  · intro V inst δ G v board;exact X14_6_9_1 board
  · intro V inst δ G v board;exact X14_6_9_2 board
  · intro V inst δ G v board;exact X14_6_9_3 board
  · intro V inst δ G v board;exact X14_6_9_4 board
  · intro V inst δ G v board;exact X14_6_10_0 board
  · intro V inst δ G v board;exact X14_6_10_1 board
  · intro V inst δ G v board;exact X14_6_10_2 board
  · intro V inst δ G v board;exact X14_6_10_3 board
  · intro V inst δ G v board;exact X14_6_10_4 board
  · intro V inst δ G v board;exact X14_6_11_0 board
  · intro V inst δ G v board;exact X14_6_11_1 board
  · intro V inst δ G v board;exact X14_6_11_2 board
  · intro V inst δ G v board;exact X14_6_11_3 board
  · intro V inst δ G v board;exact X14_6_11_4 board

theorem catalogue {p q i g : Nat} (roof : p≤14) (gap : Gap p i (i+g)) (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+g≤p) (outside : ¬(g<q+2 ∧ p+q+2≤16+g)) :
    Paid p q i g := by
  unfold Gap at gap
  have shape : p=9 ∨ p=10 ∨ p=11 ∨ p=12 ∨ p=13 ∨ p=14 := by omega
  rcases shape with rfl|rfl|rfl|rfl|rfl|rfl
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
  · have step : g=3 ∨ g=6 := by omega
    rcases step with rfl|rfl
    · intro V inst δ G v board;exact group12_3 lo hi idx outside board
    · intro V inst δ G v board;exact group12_6 lo hi idx outside board
  · have step : g=3 ∨ g=6 := by omega
    rcases step with rfl|rfl
    · intro V inst δ G v board;exact group13_3 lo hi idx outside board
    · intro V inst δ G v board;exact group13_6 lo hi idx outside board
  · have step : g=3 ∨ g=6 := by omega
    rcases step with rfl|rfl
    · intro V inst δ G v board;exact group14_3 lo hi idx outside board
    · intro V inst δ G v board;exact group14_6 lo hi idx outside board

#print axioms catalogue
end Erdos556External.C17Plans
