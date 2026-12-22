module
import all C21SelectEight
import all OddFanEngine
import all C21PlansBase00
import all C21PlansBase01
import all C21PlansBase02
import all C21PlansExtra00
import all C21PlansExtra01

namespace Erdos556External.C21Plans
open OddFanThetaProof
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768

def paint (p i : Nat) : Fin 7 :=
  let codes : Nat :=
    if p=10 then 5960386184 else
    if p=11 then 57499993736 else
    if p=12 then 449652599389 else
    if p=13 then 2969310373908 else
    if p=14 then 28780946307677 else
    if p=15 then 230246827735645 else
    if p=16 then 1841981021272669 else
    if p=17 then 14735844100586077 else
    if p=18 then 117886374725597789 else
    0
  ⟨(codes >>> (3*i))%8%7, by omega⟩

theorem group12_3 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : C21SelectEight.twin paint 12 i (i+3)=true)
    (idx : 2*i+3≤12) (outside : ¬(3<q+2 ∧ 12+q+2≤20+3)) :
    Paid 12 q i 3 20 3 15 := by
  have len : q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 13, 2*x.val+3≤12 →
      C21SelectEight.twin paint 12 x.val (x.val+3)=true →
      x.val=0 := by decide +kernel
  have ind : i=0 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl
  · rcases ind with rfl
    · intro V inst δ G v board;exact X12_3_10_0 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X12_3_11_0 board

theorem group12_6 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : C21SelectEight.twin paint 12 i (i+6)=true)
    (idx : 2*i+6≤12) (outside : ¬(6<q+2 ∧ 12+q+2≤20+6)) :
    Paid 12 q i 6 20 3 15 := by
  have len : q=4 := by omega
  have positions : ∀ x : Fin 13, 2*x.val+6≤12 →
      C21SelectEight.twin paint 12 x.val (x.val+6)=true →
      x.val=1 ∨ x.val=2 := by decide +kernel
  have ind : i=1 ∨ i=2 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X12_6_4_1 board
    · intro V inst δ G v board;exact X12_6_4_2 board

theorem group13_3 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : C21SelectEight.twin paint 13 i (i+3)=true)
    (idx : 2*i+3≤13) (outside : ¬(3<q+2 ∧ 13+q+2≤20+3)) :
    Paid 13 q i 3 20 3 15 := by
  have len : q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 14, 2*x.val+3≤13 →
      C21SelectEight.twin paint 13 x.val (x.val+3)=true →
      x.val=0 ∨ x.val=1 ∨ x.val=3 := by decide +kernel
  have ind : i=0 ∨ i=1 ∨ i=3 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl
  · rcases ind with rfl|rfl|rfl
    · intro V inst δ G v board;exact X13_3_9_0 board
    · intro V inst δ G v board;exact X13_3_9_1 board
    · intro V inst δ G v board;exact X13_3_9_3 board
  · rcases ind with rfl|rfl|rfl
    · intro V inst δ G v board;exact X13_3_10_0 board
    · intro V inst δ G v board;exact X13_3_10_1 board
    · intro V inst δ G v board;exact X13_3_10_3 board
  · rcases ind with rfl|rfl|rfl
    · intro V inst δ G v board;exact X13_3_11_0 board
    · intro V inst δ G v board;exact X13_3_11_1 board
    · intro V inst δ G v board;exact X13_3_11_3 board

theorem group13_6 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : C21SelectEight.twin paint 13 i (i+6)=true)
    (idx : 2*i+6≤13) (outside : ¬(6<q+2 ∧ 13+q+2≤20+6)) :
    Paid 13 q i 6 20 3 15 := by
  have len : q=4 := by omega
  have positions : ∀ x : Fin 14, 2*x.val+6≤13 →
      C21SelectEight.twin paint 13 x.val (x.val+6)=true →
      x.val=0 ∨ x.val=2 := by decide +kernel
  have ind : i=0 ∨ i=2 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X13_6_4_0 board
    · intro V inst δ G v board;exact X13_6_4_2 board

theorem group14_3 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : C21SelectEight.twin paint 14 i (i+3)=true)
    (idx : 2*i+3≤14) (outside : ¬(3<q+2 ∧ 14+q+2≤20+3)) :
    Paid 14 q i 3 20 3 15 := by
  have len : q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 15, 2*x.val+3≤14 →
      C21SelectEight.twin paint 14 x.val (x.val+3)=true →
      x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 := by decide +kernel
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=3 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X14_3_8_0 board
    · intro V inst δ G v board;exact X14_3_8_1 board
    · intro V inst δ G v board;exact X14_3_8_2 board
    · intro V inst δ G v board;exact X14_3_8_3 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X14_3_9_0 board
    · intro V inst δ G v board;exact X14_3_9_1 board
    · intro V inst δ G v board;exact X14_3_9_2 board
    · intro V inst δ G v board;exact X14_3_9_3 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X14_3_10_0 board
    · intro V inst δ G v board;exact X14_3_10_1 board
    · intro V inst δ G v board;exact X14_3_10_2 board
    · intro V inst δ G v board;exact X14_3_10_3 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X14_3_11_0 board
    · intro V inst δ G v board;exact X14_3_11_1 board
    · intro V inst δ G v board;exact X14_3_11_2 board
    · intro V inst δ G v board;exact X14_3_11_3 board

theorem group14_6 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : C21SelectEight.twin paint 14 i (i+6)=true)
    (idx : 2*i+6≤14) (outside : ¬(6<q+2 ∧ 14+q+2≤20+6)) :
    Paid 14 q i 6 20 3 15 := by
  have len : q=4 ∨ q=11 := by omega
  have positions : ∀ x : Fin 15, 2*x.val+6≤14 →
      C21SelectEight.twin paint 14 x.val (x.val+6)=true →
      x.val=0 := by decide +kernel
  have ind : i=0 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl
  · rcases ind with rfl
    · intro V inst δ G v board;exact X14_6_4_0 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X14_6_11_0 board

theorem group15_3 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : C21SelectEight.twin paint 15 i (i+3)=true)
    (idx : 2*i+3≤15) (outside : ¬(3<q+2 ∧ 15+q+2≤20+3)) :
    Paid 15 q i 3 20 3 15 := by
  have len : q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 16, 2*x.val+3≤15 →
      C21SelectEight.twin paint 15 x.val (x.val+3)=true →
      x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=4 ∨ x.val=6 := by decide +kernel
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=4 ∨ i=6 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X15_3_7_0 board
    · intro V inst δ G v board;exact X15_3_7_1 board
    · intro V inst δ G v board;exact X15_3_7_2 board
    · intro V inst δ G v board;exact X15_3_7_4 board
    · intro V inst δ G v board;exact X15_3_7_6 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X15_3_8_0 board
    · intro V inst δ G v board;exact X15_3_8_1 board
    · intro V inst δ G v board;exact X15_3_8_2 board
    · intro V inst δ G v board;exact X15_3_8_4 board
    · intro V inst δ G v board;exact X15_3_8_6 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X15_3_9_0 board
    · intro V inst δ G v board;exact X15_3_9_1 board
    · intro V inst δ G v board;exact X15_3_9_2 board
    · intro V inst δ G v board;exact X15_3_9_4 board
    · intro V inst δ G v board;exact X15_3_9_6 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X15_3_10_0 board
    · intro V inst δ G v board;exact X15_3_10_1 board
    · intro V inst δ G v board;exact X15_3_10_2 board
    · intro V inst δ G v board;exact X15_3_10_4 board
    · intro V inst δ G v board;exact X15_3_10_6 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X15_3_11_0 board
    · intro V inst δ G v board;exact X15_3_11_1 board
    · intro V inst δ G v board;exact X15_3_11_2 board
    · intro V inst δ G v board;exact X15_3_11_4 board
    · intro V inst δ G v board;exact X15_3_11_6 board

theorem group15_6 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : C21SelectEight.twin paint 15 i (i+6)=true)
    (idx : 2*i+6≤15) (outside : ¬(6<q+2 ∧ 15+q+2≤20+6)) :
    Paid 15 q i 6 20 3 15 := by
  have len : q=4 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 16, 2*x.val+6≤15 →
      C21SelectEight.twin paint 15 x.val (x.val+6)=true →
      x.val=1 := by decide +kernel
  have ind : i=1 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl
  · rcases ind with rfl
    · intro V inst δ G v board;exact X15_6_4_1 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X15_6_10_1 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X15_6_11_1 board

theorem group16_3 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : C21SelectEight.twin paint 16 i (i+3)=true)
    (idx : 2*i+3≤16) (outside : ¬(3<q+2 ∧ 16+q+2≤20+3)) :
    Paid 16 q i 3 20 3 15 := by
  have len : q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 17, 2*x.val+3≤16 →
      C21SelectEight.twin paint 16 x.val (x.val+3)=true →
      x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 := by decide +kernel
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X16_3_6_0 board
    · intro V inst δ G v board;exact X16_3_6_1 board
    · intro V inst δ G v board;exact X16_3_6_2 board
    · intro V inst δ G v board;exact X16_3_6_3 board
    · intro V inst δ G v board;exact X16_3_6_4 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X16_3_7_0 board
    · intro V inst δ G v board;exact X16_3_7_1 board
    · intro V inst δ G v board;exact X16_3_7_2 board
    · intro V inst δ G v board;exact X16_3_7_3 board
    · intro V inst δ G v board;exact X16_3_7_4 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X16_3_8_0 board
    · intro V inst δ G v board;exact X16_3_8_1 board
    · intro V inst δ G v board;exact X16_3_8_2 board
    · intro V inst δ G v board;exact X16_3_8_3 board
    · intro V inst δ G v board;exact X16_3_8_4 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X16_3_9_0 board
    · intro V inst δ G v board;exact X16_3_9_1 board
    · intro V inst δ G v board;exact X16_3_9_2 board
    · intro V inst δ G v board;exact X16_3_9_3 board
    · intro V inst δ G v board;exact X16_3_9_4 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X16_3_10_0 board
    · intro V inst δ G v board;exact X16_3_10_1 board
    · intro V inst δ G v board;exact X16_3_10_2 board
    · intro V inst δ G v board;exact X16_3_10_3 board
    · intro V inst δ G v board;exact X16_3_10_4 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X16_3_11_0 board
    · intro V inst δ G v board;exact X16_3_11_1 board
    · intro V inst δ G v board;exact X16_3_11_2 board
    · intro V inst δ G v board;exact X16_3_11_3 board
    · intro V inst δ G v board;exact X16_3_11_4 board

theorem group16_6 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : C21SelectEight.twin paint 16 i (i+6)=true)
    (idx : 2*i+6≤16) (outside : ¬(6<q+2 ∧ 16+q+2≤20+6)) :
    Paid 16 q i 6 20 3 15 := by
  have len : q=4 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 17, 2*x.val+6≤16 →
      C21SelectEight.twin paint 16 x.val (x.val+6)=true →
      x.val=0 ∨ x.val=1 := by decide +kernel
  have ind : i=0 ∨ i=1 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X16_6_4_0 board
    · intro V inst δ G v board;exact X16_6_4_1 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X16_6_9_0 board
    · intro V inst δ G v board;exact X16_6_9_1 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X16_6_10_0 board
    · intro V inst δ G v board;exact X16_6_10_1 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X16_6_11_0 board
    · intro V inst δ G v board;exact X16_6_11_1 board

theorem group17_3 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : C21SelectEight.twin paint 17 i (i+3)=true)
    (idx : 2*i+3≤17) (outside : ¬(3<q+2 ∧ 17+q+2≤20+3)) :
    Paid 17 q i 3 20 3 15 := by
  have len : q=5 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 18, 2*x.val+3≤17 →
      C21SelectEight.twin paint 17 x.val (x.val+3)=true →
      x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=5 ∨ x.val=7 := by decide +kernel
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=5 ∨ i=7 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X17_3_5_0 board
    · intro V inst δ G v board;exact X17_3_5_1 board
    · intro V inst δ G v board;exact X17_3_5_2 board
    · intro V inst δ G v board;exact X17_3_5_3 board
    · intro V inst δ G v board;exact X17_3_5_5 board
    · intro V inst δ G v board;exact X17_3_5_7 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X17_3_6_0 board
    · intro V inst δ G v board;exact X17_3_6_1 board
    · intro V inst δ G v board;exact X17_3_6_2 board
    · intro V inst δ G v board;exact X17_3_6_3 board
    · intro V inst δ G v board;exact X17_3_6_5 board
    · intro V inst δ G v board;exact X17_3_6_7 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X17_3_7_0 board
    · intro V inst δ G v board;exact X17_3_7_1 board
    · intro V inst δ G v board;exact X17_3_7_2 board
    · intro V inst δ G v board;exact X17_3_7_3 board
    · intro V inst δ G v board;exact X17_3_7_5 board
    · intro V inst δ G v board;exact X17_3_7_7 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X17_3_8_0 board
    · intro V inst δ G v board;exact X17_3_8_1 board
    · intro V inst δ G v board;exact X17_3_8_2 board
    · intro V inst δ G v board;exact X17_3_8_3 board
    · intro V inst δ G v board;exact X17_3_8_5 board
    · intro V inst δ G v board;exact X17_3_8_7 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X17_3_9_0 board
    · intro V inst δ G v board;exact X17_3_9_1 board
    · intro V inst δ G v board;exact X17_3_9_2 board
    · intro V inst δ G v board;exact X17_3_9_3 board
    · intro V inst δ G v board;exact X17_3_9_5 board
    · intro V inst δ G v board;exact X17_3_9_7 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X17_3_10_0 board
    · intro V inst δ G v board;exact X17_3_10_1 board
    · intro V inst δ G v board;exact X17_3_10_2 board
    · intro V inst δ G v board;exact X17_3_10_3 board
    · intro V inst δ G v board;exact X17_3_10_5 board
    · intro V inst δ G v board;exact X17_3_10_7 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X17_3_11_0 board
    · intro V inst δ G v board;exact X17_3_11_1 board
    · intro V inst δ G v board;exact X17_3_11_2 board
    · intro V inst δ G v board;exact X17_3_11_3 board
    · intro V inst δ G v board;exact X17_3_11_5 board
    · intro V inst δ G v board;exact X17_3_11_7 board

theorem group17_6 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : C21SelectEight.twin paint 17 i (i+6)=true)
    (idx : 2*i+6≤17) (outside : ¬(6<q+2 ∧ 17+q+2≤20+6)) :
    Paid 17 q i 6 20 3 15 := by
  have len : q=4 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 18, 2*x.val+6≤17 →
      C21SelectEight.twin paint 17 x.val (x.val+6)=true →
      x.val=0 ∨ x.val=2 := by decide +kernel
  have ind : i=0 ∨ i=2 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X17_6_4_0 board
    · intro V inst δ G v board;exact X17_6_4_2 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X17_6_8_0 board
    · intro V inst δ G v board;exact X17_6_8_2 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X17_6_9_0 board
    · intro V inst δ G v board;exact X17_6_9_2 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X17_6_10_0 board
    · intro V inst δ G v board;exact X17_6_10_2 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X17_6_11_0 board
    · intro V inst δ G v board;exact X17_6_11_2 board

theorem group18_3 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : C21SelectEight.twin paint 18 i (i+3)=true)
    (idx : 2*i+3≤18) (outside : ¬(3<q+2 ∧ 18+q+2≤20+3)) :
    Paid 18 q i 3 20 3 15 := by
  have len : q=4 ∨ q=5 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 19, 2*x.val+3≤18 →
      C21SelectEight.twin paint 18 x.val (x.val+3)=true →
      x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=4 ∨ x.val=5 ∨ x.val=6 := by decide +kernel
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=4 ∨ i=5 ∨ i=6 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X18_3_4_0 board
    · intro V inst δ G v board;exact X18_3_4_1 board
    · intro V inst δ G v board;exact X18_3_4_2 board
    · intro V inst δ G v board;exact X18_3_4_4 board
    · intro V inst δ G v board;exact X18_3_4_5 board
    · intro V inst δ G v board;exact X18_3_4_6 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X18_3_5_0 board
    · intro V inst δ G v board;exact X18_3_5_1 board
    · intro V inst δ G v board;exact X18_3_5_2 board
    · intro V inst δ G v board;exact X18_3_5_4 board
    · intro V inst δ G v board;exact X18_3_5_5 board
    · intro V inst δ G v board;exact X18_3_5_6 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X18_3_6_0 board
    · intro V inst δ G v board;exact X18_3_6_1 board
    · intro V inst δ G v board;exact X18_3_6_2 board
    · intro V inst δ G v board;exact X18_3_6_4 board
    · intro V inst δ G v board;exact X18_3_6_5 board
    · intro V inst δ G v board;exact X18_3_6_6 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X18_3_7_0 board
    · intro V inst δ G v board;exact X18_3_7_1 board
    · intro V inst δ G v board;exact X18_3_7_2 board
    · intro V inst δ G v board;exact X18_3_7_4 board
    · intro V inst δ G v board;exact X18_3_7_5 board
    · intro V inst δ G v board;exact X18_3_7_6 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X18_3_8_0 board
    · intro V inst δ G v board;exact X18_3_8_1 board
    · intro V inst δ G v board;exact X18_3_8_2 board
    · intro V inst δ G v board;exact X18_3_8_4 board
    · intro V inst δ G v board;exact X18_3_8_5 board
    · intro V inst δ G v board;exact X18_3_8_6 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X18_3_9_0 board
    · intro V inst δ G v board;exact X18_3_9_1 board
    · intro V inst δ G v board;exact X18_3_9_2 board
    · intro V inst δ G v board;exact X18_3_9_4 board
    · intro V inst δ G v board;exact X18_3_9_5 board
    · intro V inst δ G v board;exact X18_3_9_6 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X18_3_10_0 board
    · intro V inst δ G v board;exact X18_3_10_1 board
    · intro V inst δ G v board;exact X18_3_10_2 board
    · intro V inst δ G v board;exact X18_3_10_4 board
    · intro V inst δ G v board;exact X18_3_10_5 board
    · intro V inst δ G v board;exact X18_3_10_6 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X18_3_11_0 board
    · intro V inst δ G v board;exact X18_3_11_1 board
    · intro V inst δ G v board;exact X18_3_11_2 board
    · intro V inst δ G v board;exact X18_3_11_4 board
    · intro V inst δ G v board;exact X18_3_11_5 board
    · intro V inst δ G v board;exact X18_3_11_6 board

theorem group18_6 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : C21SelectEight.twin paint 18 i (i+6)=true)
    (idx : 2*i+6≤18) (outside : ¬(6<q+2 ∧ 18+q+2≤20+6)) :
    Paid 18 q i 6 20 3 15 := by
  have len : q=4 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 19, 2*x.val+6≤18 →
      C21SelectEight.twin paint 18 x.val (x.val+6)=true →
      x.val=1 ∨ x.val=2 ∨ x.val=6 := by decide +kernel
  have ind : i=1 ∨ i=2 ∨ i=6 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl|rfl
    · intro V inst δ G v board;exact X18_6_4_1 board
    · intro V inst δ G v board;exact X18_6_4_2 board
    · intro V inst δ G v board;exact X18_6_4_6 board
  · rcases ind with rfl|rfl|rfl
    · intro V inst δ G v board;exact X18_6_7_1 board
    · intro V inst δ G v board;exact X18_6_7_2 board
    · intro V inst δ G v board;exact X18_6_7_6 board
  · rcases ind with rfl|rfl|rfl
    · intro V inst δ G v board;exact X18_6_8_1 board
    · intro V inst δ G v board;exact X18_6_8_2 board
    · intro V inst δ G v board;exact X18_6_8_6 board
  · rcases ind with rfl|rfl|rfl
    · intro V inst δ G v board;exact X18_6_9_1 board
    · intro V inst δ G v board;exact X18_6_9_2 board
    · intro V inst δ G v board;exact X18_6_9_6 board
  · rcases ind with rfl|rfl|rfl
    · intro V inst δ G v board;exact X18_6_10_1 board
    · intro V inst δ G v board;exact X18_6_10_2 board
    · intro V inst δ G v board;exact X18_6_10_6 board
  · rcases ind with rfl|rfl|rfl
    · intro V inst δ G v board;exact X18_6_11_1 board
    · intro V inst δ G v board;exact X18_6_11_2 board
    · intro V inst δ G v board;exact X18_6_11_6 board

theorem catalogue : OddFanClose.Catalogue (C21SelectEight.Gap paint) 20 3 15 := by
  intro p q i g roof gap lo hi idx outside
  unfold C21SelectEight.Gap at gap
  change p≤18 at roof
  have first : 10≤p := by omega
  have pos : 0<g := by omega
  have hsector : C21SelectEight.twin paint p i (i+g)=true := by
    rcases gap with h|h|h|h
    · omega
    · omega
    · omega
    exact h.2.2
  clear gap
  rcases (by omega : p=10 ∨ 11≤p) with rfl|more10
  · have filterGap : ∀ x y : Fin 11, 0<y.val → 2*x.val+y.val≤10 →
        C21SelectEight.twin paint 10 x.val (x.val+y.val)=true →
        (y.val<6 ∧ 23≤20+y.val) ∨ False := by decide +kernel
    have step : (g<6 ∧ 23≤20+g) ∨ False :=
      filterGap ⟨i,by omega⟩ ⟨g,by omega⟩ pos idx hsector
    rcases step with easy|impossible
    · omega
    exact impossible.elim
  rcases (by omega : p=11 ∨ 12≤p) with rfl|more11
  · have filterGap : ∀ x y : Fin 12, 0<y.val → 2*x.val+y.val≤11 →
        C21SelectEight.twin paint 11 x.val (x.val+y.val)=true →
        (y.val<6 ∧ 24≤20+y.val) ∨ False := by decide +kernel
    have step : (g<6 ∧ 24≤20+g) ∨ False :=
      filterGap ⟨i,by omega⟩ ⟨g,by omega⟩ pos idx hsector
    rcases step with easy|impossible
    · omega
    exact impossible.elim
  rcases (by omega : p=12 ∨ 13≤p) with rfl|more12
  · have filterGap : ∀ x y : Fin 13, 0<y.val → 2*x.val+y.val≤12 →
        C21SelectEight.twin paint 12 x.val (x.val+y.val)=true →
        (y.val<6 ∧ 25≤20+y.val) ∨ y.val=3 ∨ y.val=6 := by decide +kernel
    have step : (g<6 ∧ 25≤20+g) ∨ g=3 ∨ g=6 :=
      filterGap ⟨i,by omega⟩ ⟨g,by omega⟩ pos idx hsector
    rcases step with easy|rfl|rfl
    · omega
    · intro V inst δ G v board;exact group12_3 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group12_6 lo hi hsector idx outside board
  rcases (by omega : p=13 ∨ 14≤p) with rfl|more13
  · have filterGap : ∀ x y : Fin 14, 0<y.val → 2*x.val+y.val≤13 →
        C21SelectEight.twin paint 13 x.val (x.val+y.val)=true →
        (y.val<6 ∧ 26≤20+y.val) ∨ y.val=3 ∨ y.val=6 := by decide +kernel
    have step : (g<6 ∧ 26≤20+g) ∨ g=3 ∨ g=6 :=
      filterGap ⟨i,by omega⟩ ⟨g,by omega⟩ pos idx hsector
    rcases step with easy|rfl|rfl
    · omega
    · intro V inst δ G v board;exact group13_3 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group13_6 lo hi hsector idx outside board
  rcases (by omega : p=14 ∨ 15≤p) with rfl|more14
  · have filterGap : ∀ x y : Fin 15, 0<y.val → 2*x.val+y.val≤14 →
        C21SelectEight.twin paint 14 x.val (x.val+y.val)=true →
        (y.val<6 ∧ 27≤20+y.val) ∨ y.val=3 ∨ y.val=6 := by decide +kernel
    have step : (g<6 ∧ 27≤20+g) ∨ g=3 ∨ g=6 :=
      filterGap ⟨i,by omega⟩ ⟨g,by omega⟩ pos idx hsector
    rcases step with easy|rfl|rfl
    · omega
    · intro V inst δ G v board;exact group14_3 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group14_6 lo hi hsector idx outside board
  rcases (by omega : p=15 ∨ 16≤p) with rfl|more15
  · have filterGap : ∀ x y : Fin 16, 0<y.val → 2*x.val+y.val≤15 →
        C21SelectEight.twin paint 15 x.val (x.val+y.val)=true →
        (y.val<6 ∧ 28≤20+y.val) ∨ y.val=3 ∨ y.val=6 := by decide +kernel
    have step : (g<6 ∧ 28≤20+g) ∨ g=3 ∨ g=6 :=
      filterGap ⟨i,by omega⟩ ⟨g,by omega⟩ pos idx hsector
    rcases step with easy|rfl|rfl
    · omega
    · intro V inst δ G v board;exact group15_3 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group15_6 lo hi hsector idx outside board
  rcases (by omega : p=16 ∨ 17≤p) with rfl|more16
  · have filterGap : ∀ x y : Fin 17, 0<y.val → 2*x.val+y.val≤16 →
        C21SelectEight.twin paint 16 x.val (x.val+y.val)=true →
        (y.val<6 ∧ 29≤20+y.val) ∨ y.val=3 ∨ y.val=6 := by decide +kernel
    have step : (g<6 ∧ 29≤20+g) ∨ g=3 ∨ g=6 :=
      filterGap ⟨i,by omega⟩ ⟨g,by omega⟩ pos idx hsector
    rcases step with easy|rfl|rfl
    · omega
    · intro V inst δ G v board;exact group16_3 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group16_6 lo hi hsector idx outside board
  rcases (by omega : p=17 ∨ 18≤p) with rfl|more17
  · have filterGap : ∀ x y : Fin 18, 0<y.val → 2*x.val+y.val≤17 →
        C21SelectEight.twin paint 17 x.val (x.val+y.val)=true →
        (y.val<6 ∧ 30≤20+y.val) ∨ y.val=3 ∨ y.val=6 := by decide +kernel
    have step : (g<6 ∧ 30≤20+g) ∨ g=3 ∨ g=6 :=
      filterGap ⟨i,by omega⟩ ⟨g,by omega⟩ pos idx hsector
    rcases step with easy|rfl|rfl
    · omega
    · intro V inst δ G v board;exact group17_3 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group17_6 lo hi hsector idx outside board
  rcases (by omega : p=18 ∨ 19≤p) with rfl|more18
  · have filterGap : ∀ x y : Fin 19, 0<y.val → 2*x.val+y.val≤18 →
        C21SelectEight.twin paint 18 x.val (x.val+y.val)=true →
        (y.val<6 ∧ 31≤20+y.val) ∨ y.val=3 ∨ y.val=6 := by decide +kernel
    have step : (g<6 ∧ 31≤20+g) ∨ g=3 ∨ g=6 :=
      filterGap ⟨i,by omega⟩ ⟨g,by omega⟩ pos idx hsector
    rcases step with easy|rfl|rfl
    · omega
    · intro V inst δ G v board;exact group18_3 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group18_6 lo hi hsector idx outside board
  omega

#print axioms catalogue
end Erdos556External.C21Plans
