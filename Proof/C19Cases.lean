module
import all C19Departure
import all OddFanEngine
import all C19PlansBase00
import all C19PlansBase01
import all C19PlansBase02
import all C19PlansBase03
import all C19PlansBase04
import all C19PlansExtra00
import all C19PlansExtra01

namespace Erdos556External.C19Plans
open OddFanThetaProof
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 32768

theorem group10_2 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+2≤10) (outside : ¬(2<q+2 ∧ 10+q+2≤18+2)) :
    Paid 10 q i 2 18 3 14 := by
  have len : q=9 ∨ q=10 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases len with rfl|rfl|rfl
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X10_2_9_0 board
    · intro V inst δ G v board;exact X10_2_9_1 board
    · intro V inst δ G v board;exact X10_2_9_2 board
    · intro V inst δ G v board;exact X10_2_9_3 board
    · intro V inst δ G v board;exact X10_2_9_4 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X10_2_10_0 board
    · intro V inst δ G v board;exact X10_2_10_1 board
    · intro V inst δ G v board;exact X10_2_10_2 board
    · intro V inst δ G v board;exact X10_2_10_3 board
    · intro V inst δ G v board;exact X10_2_10_4 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X10_2_11_0 board
    · intro V inst δ G v board;exact X10_2_11_1 board
    · intro V inst δ G v board;exact X10_2_11_2 board
    · intro V inst δ G v board;exact X10_2_11_3 board
    · intro V inst δ G v board;exact X10_2_11_4 board

theorem group10_4 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+4≤10) (outside : ¬(4<q+2 ∧ 10+q+2≤18+4)) :
    Paid 10 q i 4 18 3 14 := by
  have len : q=11 := by omega
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases len with rfl
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X10_4_11_0 board
    · intro V inst δ G v board;exact X10_4_11_1 board
    · intro V inst δ G v board;exact X10_4_11_2 board
    · intro V inst δ G v board;exact X10_4_11_3 board

theorem group11_2 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+2≤11) (outside : ¬(2<q+2 ∧ 11+q+2≤18+2)) :
    Paid 11 q i 2 18 3 14 := by
  have len : q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases len with rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X11_2_8_0 board
    · intro V inst δ G v board;exact X11_2_8_1 board
    · intro V inst δ G v board;exact X11_2_8_2 board
    · intro V inst δ G v board;exact X11_2_8_3 board
    · intro V inst δ G v board;exact X11_2_8_4 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X11_2_9_0 board
    · intro V inst δ G v board;exact X11_2_9_1 board
    · intro V inst δ G v board;exact X11_2_9_2 board
    · intro V inst δ G v board;exact X11_2_9_3 board
    · intro V inst δ G v board;exact X11_2_9_4 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X11_2_10_0 board
    · intro V inst δ G v board;exact X11_2_10_1 board
    · intro V inst δ G v board;exact X11_2_10_2 board
    · intro V inst δ G v board;exact X11_2_10_3 board
    · intro V inst δ G v board;exact X11_2_10_4 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X11_2_11_0 board
    · intro V inst δ G v board;exact X11_2_11_1 board
    · intro V inst δ G v board;exact X11_2_11_2 board
    · intro V inst δ G v board;exact X11_2_11_3 board
    · intro V inst δ G v board;exact X11_2_11_4 board

theorem group11_4 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+4≤11) (outside : ¬(4<q+2 ∧ 11+q+2≤18+4)) :
    Paid 11 q i 4 18 3 14 := by
  have len : q=10 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases len with rfl|rfl
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X11_4_10_0 board
    · intro V inst δ G v board;exact X11_4_10_1 board
    · intro V inst δ G v board;exact X11_4_10_2 board
    · intro V inst δ G v board;exact X11_4_10_3 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X11_4_11_0 board
    · intro V inst δ G v board;exact X11_4_11_1 board
    · intro V inst δ G v board;exact X11_4_11_2 board
    · intro V inst δ G v board;exact X11_4_11_3 board

theorem group12_3 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+3≤12) (outside : ¬(3<q+2 ∧ 12+q+2≤18+3)) :
    Paid 12 q i 3 18 3 14 := by
  have len : q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases len with rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X12_3_8_0 board
    · intro V inst δ G v board;exact X12_3_8_1 board
    · intro V inst δ G v board;exact X12_3_8_2 board
    · intro V inst δ G v board;exact X12_3_8_3 board
    · intro V inst δ G v board;exact X12_3_8_4 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X12_3_9_0 board
    · intro V inst δ G v board;exact X12_3_9_1 board
    · intro V inst δ G v board;exact X12_3_9_2 board
    · intro V inst δ G v board;exact X12_3_9_3 board
    · intro V inst δ G v board;exact X12_3_9_4 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X12_3_10_0 board
    · intro V inst δ G v board;exact X12_3_10_1 board
    · intro V inst δ G v board;exact X12_3_10_2 board
    · intro V inst δ G v board;exact X12_3_10_3 board
    · intro V inst δ G v board;exact X12_3_10_4 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X12_3_11_0 board
    · intro V inst δ G v board;exact X12_3_11_1 board
    · intro V inst δ G v board;exact X12_3_11_2 board
    · intro V inst δ G v board;exact X12_3_11_3 board
    · intro V inst δ G v board;exact X12_3_11_4 board

theorem group12_6 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+6≤12) (outside : ¬(6<q+2 ∧ 12+q+2≤18+6)) :
    Paid 12 q i 6 18 3 14 := by
  have len : q=4 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases len with rfl|rfl
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X12_6_4_0 board
    · intro V inst δ G v board;exact X12_6_4_1 board
    · intro V inst δ G v board;exact X12_6_4_2 board
    · intro V inst δ G v board;exact X12_6_4_3 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X12_6_11_0 board
    · intro V inst δ G v board;exact X12_6_11_1 board
    · intro V inst δ G v board;exact X12_6_11_2 board
    · intro V inst δ G v board;exact X12_6_11_3 board

theorem group13_3 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+3≤13) (outside : ¬(3<q+2 ∧ 13+q+2≤18+3)) :
    Paid 13 q i 3 18 3 14 := by
  have len : q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases len with rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X13_3_7_0 board
    · intro V inst δ G v board;exact X13_3_7_1 board
    · intro V inst δ G v board;exact X13_3_7_2 board
    · intro V inst δ G v board;exact X13_3_7_3 board
    · intro V inst δ G v board;exact X13_3_7_4 board
    · intro V inst δ G v board;exact X13_3_7_5 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X13_3_8_0 board
    · intro V inst δ G v board;exact X13_3_8_1 board
    · intro V inst δ G v board;exact X13_3_8_2 board
    · intro V inst δ G v board;exact X13_3_8_3 board
    · intro V inst δ G v board;exact X13_3_8_4 board
    · intro V inst δ G v board;exact X13_3_8_5 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X13_3_9_0 board
    · intro V inst δ G v board;exact X13_3_9_1 board
    · intro V inst δ G v board;exact X13_3_9_2 board
    · intro V inst δ G v board;exact X13_3_9_3 board
    · intro V inst δ G v board;exact X13_3_9_4 board
    · intro V inst δ G v board;exact X13_3_9_5 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X13_3_10_0 board
    · intro V inst δ G v board;exact X13_3_10_1 board
    · intro V inst δ G v board;exact X13_3_10_2 board
    · intro V inst δ G v board;exact X13_3_10_3 board
    · intro V inst δ G v board;exact X13_3_10_4 board
    · intro V inst δ G v board;exact X13_3_10_5 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X13_3_11_0 board
    · intro V inst δ G v board;exact X13_3_11_1 board
    · intro V inst δ G v board;exact X13_3_11_2 board
    · intro V inst δ G v board;exact X13_3_11_3 board
    · intro V inst δ G v board;exact X13_3_11_4 board
    · intro V inst δ G v board;exact X13_3_11_5 board

theorem group13_6 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+6≤13) (outside : ¬(6<q+2 ∧ 13+q+2≤18+6)) :
    Paid 13 q i 6 18 3 14 := by
  have len : q=4 ∨ q=10 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases len with rfl|rfl|rfl
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X13_6_4_0 board
    · intro V inst δ G v board;exact X13_6_4_1 board
    · intro V inst δ G v board;exact X13_6_4_2 board
    · intro V inst δ G v board;exact X13_6_4_3 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X13_6_10_0 board
    · intro V inst δ G v board;exact X13_6_10_1 board
    · intro V inst δ G v board;exact X13_6_10_2 board
    · intro V inst δ G v board;exact X13_6_10_3 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X13_6_11_0 board
    · intro V inst δ G v board;exact X13_6_11_1 board
    · intro V inst δ G v board;exact X13_6_11_2 board
    · intro V inst δ G v board;exact X13_6_11_3 board

theorem group14_3 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+3≤14) (outside : ¬(3<q+2 ∧ 14+q+2≤18+3)) :
    Paid 14 q i 3 18 3 14 := by
  have len : q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X14_3_6_0 board
    · intro V inst δ G v board;exact X14_3_6_1 board
    · intro V inst δ G v board;exact X14_3_6_2 board
    · intro V inst δ G v board;exact X14_3_6_3 board
    · intro V inst δ G v board;exact X14_3_6_4 board
    · intro V inst δ G v board;exact X14_3_6_5 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X14_3_7_0 board
    · intro V inst δ G v board;exact X14_3_7_1 board
    · intro V inst δ G v board;exact X14_3_7_2 board
    · intro V inst δ G v board;exact X14_3_7_3 board
    · intro V inst δ G v board;exact X14_3_7_4 board
    · intro V inst δ G v board;exact X14_3_7_5 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X14_3_8_0 board
    · intro V inst δ G v board;exact X14_3_8_1 board
    · intro V inst δ G v board;exact X14_3_8_2 board
    · intro V inst δ G v board;exact X14_3_8_3 board
    · intro V inst δ G v board;exact X14_3_8_4 board
    · intro V inst δ G v board;exact X14_3_8_5 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X14_3_9_0 board
    · intro V inst δ G v board;exact X14_3_9_1 board
    · intro V inst δ G v board;exact X14_3_9_2 board
    · intro V inst δ G v board;exact X14_3_9_3 board
    · intro V inst δ G v board;exact X14_3_9_4 board
    · intro V inst δ G v board;exact X14_3_9_5 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X14_3_10_0 board
    · intro V inst δ G v board;exact X14_3_10_1 board
    · intro V inst δ G v board;exact X14_3_10_2 board
    · intro V inst δ G v board;exact X14_3_10_3 board
    · intro V inst δ G v board;exact X14_3_10_4 board
    · intro V inst δ G v board;exact X14_3_10_5 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X14_3_11_0 board
    · intro V inst δ G v board;exact X14_3_11_1 board
    · intro V inst δ G v board;exact X14_3_11_2 board
    · intro V inst δ G v board;exact X14_3_11_3 board
    · intro V inst δ G v board;exact X14_3_11_4 board
    · intro V inst δ G v board;exact X14_3_11_5 board

theorem group14_6 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+6≤14) (outside : ¬(6<q+2 ∧ 14+q+2≤18+6)) :
    Paid 14 q i 6 18 3 14 := by
  have len : q=4 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases len with rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X14_6_4_0 board
    · intro V inst δ G v board;exact X14_6_4_1 board
    · intro V inst δ G v board;exact X14_6_4_2 board
    · intro V inst δ G v board;exact X14_6_4_3 board
    · intro V inst δ G v board;exact X14_6_4_4 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X14_6_9_0 board
    · intro V inst δ G v board;exact X14_6_9_1 board
    · intro V inst δ G v board;exact X14_6_9_2 board
    · intro V inst δ G v board;exact X14_6_9_3 board
    · intro V inst δ G v board;exact X14_6_9_4 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X14_6_10_0 board
    · intro V inst δ G v board;exact X14_6_10_1 board
    · intro V inst δ G v board;exact X14_6_10_2 board
    · intro V inst δ G v board;exact X14_6_10_3 board
    · intro V inst δ G v board;exact X14_6_10_4 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X14_6_11_0 board
    · intro V inst δ G v board;exact X14_6_11_1 board
    · intro V inst δ G v board;exact X14_6_11_2 board
    · intro V inst δ G v board;exact X14_6_11_3 board
    · intro V inst δ G v board;exact X14_6_11_4 board

theorem group15_3 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+3≤15) (outside : ¬(3<q+2 ∧ 15+q+2≤18+3)) :
    Paid 15 q i 3 18 3 14 := by
  have len : q=5 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X15_3_5_0 board
    · intro V inst δ G v board;exact X15_3_5_1 board
    · intro V inst δ G v board;exact X15_3_5_2 board
    · intro V inst δ G v board;exact X15_3_5_3 board
    · intro V inst δ G v board;exact X15_3_5_4 board
    · intro V inst δ G v board;exact X15_3_5_5 board
    · intro V inst δ G v board;exact X15_3_5_6 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X15_3_6_0 board
    · intro V inst δ G v board;exact X15_3_6_1 board
    · intro V inst δ G v board;exact X15_3_6_2 board
    · intro V inst δ G v board;exact X15_3_6_3 board
    · intro V inst δ G v board;exact X15_3_6_4 board
    · intro V inst δ G v board;exact X15_3_6_5 board
    · intro V inst δ G v board;exact X15_3_6_6 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X15_3_7_0 board
    · intro V inst δ G v board;exact X15_3_7_1 board
    · intro V inst δ G v board;exact X15_3_7_2 board
    · intro V inst δ G v board;exact X15_3_7_3 board
    · intro V inst δ G v board;exact X15_3_7_4 board
    · intro V inst δ G v board;exact X15_3_7_5 board
    · intro V inst δ G v board;exact X15_3_7_6 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X15_3_8_0 board
    · intro V inst δ G v board;exact X15_3_8_1 board
    · intro V inst δ G v board;exact X15_3_8_2 board
    · intro V inst δ G v board;exact X15_3_8_3 board
    · intro V inst δ G v board;exact X15_3_8_4 board
    · intro V inst δ G v board;exact X15_3_8_5 board
    · intro V inst δ G v board;exact X15_3_8_6 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X15_3_9_0 board
    · intro V inst δ G v board;exact X15_3_9_1 board
    · intro V inst δ G v board;exact X15_3_9_2 board
    · intro V inst δ G v board;exact X15_3_9_3 board
    · intro V inst δ G v board;exact X15_3_9_4 board
    · intro V inst δ G v board;exact X15_3_9_5 board
    · intro V inst δ G v board;exact X15_3_9_6 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X15_3_10_0 board
    · intro V inst δ G v board;exact X15_3_10_1 board
    · intro V inst δ G v board;exact X15_3_10_2 board
    · intro V inst δ G v board;exact X15_3_10_3 board
    · intro V inst δ G v board;exact X15_3_10_4 board
    · intro V inst δ G v board;exact X15_3_10_5 board
    · intro V inst δ G v board;exact X15_3_10_6 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X15_3_11_0 board
    · intro V inst δ G v board;exact X15_3_11_1 board
    · intro V inst δ G v board;exact X15_3_11_2 board
    · intro V inst δ G v board;exact X15_3_11_3 board
    · intro V inst δ G v board;exact X15_3_11_4 board
    · intro V inst δ G v board;exact X15_3_11_5 board
    · intro V inst δ G v board;exact X15_3_11_6 board

theorem group15_6 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+6≤15) (outside : ¬(6<q+2 ∧ 15+q+2≤18+6)) :
    Paid 15 q i 6 18 3 14 := by
  have len : q=4 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases len with rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X15_6_4_0 board
    · intro V inst δ G v board;exact X15_6_4_1 board
    · intro V inst δ G v board;exact X15_6_4_2 board
    · intro V inst δ G v board;exact X15_6_4_3 board
    · intro V inst δ G v board;exact X15_6_4_4 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X15_6_8_0 board
    · intro V inst δ G v board;exact X15_6_8_1 board
    · intro V inst δ G v board;exact X15_6_8_2 board
    · intro V inst δ G v board;exact X15_6_8_3 board
    · intro V inst δ G v board;exact X15_6_8_4 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X15_6_9_0 board
    · intro V inst δ G v board;exact X15_6_9_1 board
    · intro V inst δ G v board;exact X15_6_9_2 board
    · intro V inst δ G v board;exact X15_6_9_3 board
    · intro V inst δ G v board;exact X15_6_9_4 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X15_6_10_0 board
    · intro V inst δ G v board;exact X15_6_10_1 board
    · intro V inst δ G v board;exact X15_6_10_2 board
    · intro V inst δ G v board;exact X15_6_10_3 board
    · intro V inst δ G v board;exact X15_6_10_4 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X15_6_11_0 board
    · intro V inst δ G v board;exact X15_6_11_1 board
    · intro V inst δ G v board;exact X15_6_11_2 board
    · intro V inst δ G v board;exact X15_6_11_3 board
    · intro V inst δ G v board;exact X15_6_11_4 board

theorem group16_3 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+3≤16) (outside : ¬(3<q+2 ∧ 16+q+2≤18+3)) :
    Paid 16 q i 3 18 3 14 := by
  have len : q=4 ∨ q=5 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X16_3_4_0 board
    · intro V inst δ G v board;exact X16_3_4_1 board
    · intro V inst δ G v board;exact X16_3_4_2 board
    · intro V inst δ G v board;exact X16_3_4_3 board
    · intro V inst δ G v board;exact X16_3_4_4 board
    · intro V inst δ G v board;exact X16_3_4_5 board
    · intro V inst δ G v board;exact X16_3_4_6 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X16_3_5_0 board
    · intro V inst δ G v board;exact X16_3_5_1 board
    · intro V inst δ G v board;exact X16_3_5_2 board
    · intro V inst δ G v board;exact X16_3_5_3 board
    · intro V inst δ G v board;exact X16_3_5_4 board
    · intro V inst δ G v board;exact X16_3_5_5 board
    · intro V inst δ G v board;exact X16_3_5_6 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X16_3_6_0 board
    · intro V inst δ G v board;exact X16_3_6_1 board
    · intro V inst δ G v board;exact X16_3_6_2 board
    · intro V inst δ G v board;exact X16_3_6_3 board
    · intro V inst δ G v board;exact X16_3_6_4 board
    · intro V inst δ G v board;exact X16_3_6_5 board
    · intro V inst δ G v board;exact X16_3_6_6 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X16_3_7_0 board
    · intro V inst δ G v board;exact X16_3_7_1 board
    · intro V inst δ G v board;exact X16_3_7_2 board
    · intro V inst δ G v board;exact X16_3_7_3 board
    · intro V inst δ G v board;exact X16_3_7_4 board
    · intro V inst δ G v board;exact X16_3_7_5 board
    · intro V inst δ G v board;exact X16_3_7_6 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X16_3_8_0 board
    · intro V inst δ G v board;exact X16_3_8_1 board
    · intro V inst δ G v board;exact X16_3_8_2 board
    · intro V inst δ G v board;exact X16_3_8_3 board
    · intro V inst δ G v board;exact X16_3_8_4 board
    · intro V inst δ G v board;exact X16_3_8_5 board
    · intro V inst δ G v board;exact X16_3_8_6 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X16_3_9_0 board
    · intro V inst δ G v board;exact X16_3_9_1 board
    · intro V inst δ G v board;exact X16_3_9_2 board
    · intro V inst δ G v board;exact X16_3_9_3 board
    · intro V inst δ G v board;exact X16_3_9_4 board
    · intro V inst δ G v board;exact X16_3_9_5 board
    · intro V inst δ G v board;exact X16_3_9_6 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X16_3_10_0 board
    · intro V inst δ G v board;exact X16_3_10_1 board
    · intro V inst δ G v board;exact X16_3_10_2 board
    · intro V inst δ G v board;exact X16_3_10_3 board
    · intro V inst δ G v board;exact X16_3_10_4 board
    · intro V inst δ G v board;exact X16_3_10_5 board
    · intro V inst δ G v board;exact X16_3_10_6 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X16_3_11_0 board
    · intro V inst δ G v board;exact X16_3_11_1 board
    · intro V inst δ G v board;exact X16_3_11_2 board
    · intro V inst δ G v board;exact X16_3_11_3 board
    · intro V inst δ G v board;exact X16_3_11_4 board
    · intro V inst δ G v board;exact X16_3_11_5 board
    · intro V inst δ G v board;exact X16_3_11_6 board

theorem group16_6 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (idx : 2*i+6≤16) (outside : ¬(6<q+2 ∧ 16+q+2≤18+6)) :
    Paid 16 q i 6 18 3 14 := by
  have len : q=4 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X16_6_4_0 board
    · intro V inst δ G v board;exact X16_6_4_1 board
    · intro V inst δ G v board;exact X16_6_4_2 board
    · intro V inst δ G v board;exact X16_6_4_3 board
    · intro V inst δ G v board;exact X16_6_4_4 board
    · intro V inst δ G v board;exact X16_6_4_5 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X16_6_7_0 board
    · intro V inst δ G v board;exact X16_6_7_1 board
    · intro V inst δ G v board;exact X16_6_7_2 board
    · intro V inst δ G v board;exact X16_6_7_3 board
    · intro V inst δ G v board;exact X16_6_7_4 board
    · intro V inst δ G v board;exact X16_6_7_5 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X16_6_8_0 board
    · intro V inst δ G v board;exact X16_6_8_1 board
    · intro V inst δ G v board;exact X16_6_8_2 board
    · intro V inst δ G v board;exact X16_6_8_3 board
    · intro V inst δ G v board;exact X16_6_8_4 board
    · intro V inst δ G v board;exact X16_6_8_5 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X16_6_9_0 board
    · intro V inst δ G v board;exact X16_6_9_1 board
    · intro V inst δ G v board;exact X16_6_9_2 board
    · intro V inst δ G v board;exact X16_6_9_3 board
    · intro V inst δ G v board;exact X16_6_9_4 board
    · intro V inst δ G v board;exact X16_6_9_5 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X16_6_10_0 board
    · intro V inst δ G v board;exact X16_6_10_1 board
    · intro V inst δ G v board;exact X16_6_10_2 board
    · intro V inst δ G v board;exact X16_6_10_3 board
    · intro V inst δ G v board;exact X16_6_10_4 board
    · intro V inst δ G v board;exact X16_6_10_5 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X16_6_11_0 board
    · intro V inst δ G v board;exact X16_6_11_1 board
    · intro V inst δ G v board;exact X16_6_11_2 board
    · intro V inst δ G v board;exact X16_6_11_3 board
    · intro V inst δ G v board;exact X16_6_11_4 board
    · intro V inst δ G v board;exact X16_6_11_5 board

theorem catalogue : OddFanClose.Catalogue C19Departure.Gap 18 3 14 := by
  intro p q i g roof gap lo hi idx outside
  unfold C19Departure.Gap at gap
  change p≤16 at roof
  have first : 10≤p := by omega
  rcases (by omega : p=10 ∨ 11≤p) with rfl|more10
  · have step : g=2 ∨ g=4 := by omega
    rcases step with rfl|rfl
    · intro V inst δ G v board;exact group10_2 lo hi idx outside board
    · intro V inst δ G v board;exact group10_4 lo hi idx outside board
  rcases (by omega : p=11 ∨ 12≤p) with rfl|more11
  · have step : g=2 ∨ g=4 := by omega
    rcases step with rfl|rfl
    · intro V inst δ G v board;exact group11_2 lo hi idx outside board
    · intro V inst δ G v board;exact group11_4 lo hi idx outside board
  rcases (by omega : p=12 ∨ 13≤p) with rfl|more12
  · have step : g=3 ∨ g=6 := by omega
    rcases step with rfl|rfl
    · intro V inst δ G v board;exact group12_3 lo hi idx outside board
    · intro V inst δ G v board;exact group12_6 lo hi idx outside board
  rcases (by omega : p=13 ∨ 14≤p) with rfl|more13
  · have step : g=3 ∨ g=6 := by omega
    rcases step with rfl|rfl
    · intro V inst δ G v board;exact group13_3 lo hi idx outside board
    · intro V inst δ G v board;exact group13_6 lo hi idx outside board
  rcases (by omega : p=14 ∨ 15≤p) with rfl|more14
  · have step : g=3 ∨ g=6 := by omega
    rcases step with rfl|rfl
    · intro V inst δ G v board;exact group14_3 lo hi idx outside board
    · intro V inst δ G v board;exact group14_6 lo hi idx outside board
  rcases (by omega : p=15 ∨ 16≤p) with rfl|more15
  · have step : g=3 ∨ g=6 := by omega
    rcases step with rfl|rfl
    · intro V inst δ G v board;exact group15_3 lo hi idx outside board
    · intro V inst δ G v board;exact group15_6 lo hi idx outside board
  rcases (by omega : p=16 ∨ 17≤p) with rfl|more16
  · have step : g=3 ∨ g=6 := by omega
    rcases step with rfl|rfl
    · intro V inst δ G v board;exact group16_3 lo hi idx outside board
    · intro V inst δ G v board;exact group16_6 lo hi idx outside board
  omega

#print axioms catalogue
end Erdos556External.C19Plans
