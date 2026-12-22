module
import all OddNineDeparture
import all OddFanEngine
import all C23PlansBase00
import all C23PlansBase01
import all C23PlansBase02
import all C23PlansBase03
import all C23PlansExtra00
import all C23PlansExtra01
import all C23PlansExtra02
import all C23PlansExtra03
import all C23PlansExtra04

namespace Erdos556External.C23Plans
open OddFanThetaProof
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 1000000

def paint (p i : Nat) : Fin 8 :=
  let codes : Nat :=
    if p=12 then 342194947720 else
    if p=13 then 3090974017160 else
    if p=14 then 6163092940816 else
    if p=15 then 51260260442384 else
    if p=16 then 410791870924048 else
    if p=17 then 3280493731143952 else
    if p=18 then 25241417386829840 else
    if p=19 then 209836003408683280 else
    if p=20 then 8031235724515218440 else
    0
  ⟨(codes >>> (3*i))%8, by omega⟩

theorem group14_2 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 14 i (i+2)=true)
    (idx : 2*i+2≤14) (outside : ¬(2<q+2 ∧ 14+q+2≤22+2)) :
    Paid 14 q i 2 22 3 16 := by
  have len : q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 15, 2*x.val+2≤14 →
      OddNineDeparture.twin paint 14 x.val (x.val+2)=true →
      x.val=0 := by decide +kernel
  have ind : i=0 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl
  · rcases ind with rfl
    · intro V inst δ G v board;exact X14_2_9_0 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X14_2_10_0 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X14_2_11_0 board

theorem group14_3 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 14 i (i+3)=true)
    (idx : 2*i+3≤14) (outside : ¬(3<q+2 ∧ 14+q+2≤22+3)) :
    Paid 14 q i 3 22 3 16 := by
  have len : q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 15, 2*x.val+3≤14 →
      OddNineDeparture.twin paint 14 x.val (x.val+3)=true →
      x.val=1 := by decide +kernel
  have ind : i=1 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl
  · rcases ind with rfl
    · intro V inst δ G v board;exact X14_3_10_1 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X14_3_11_1 board

theorem group14_4 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 14 i (i+4)=true)
    (idx : 2*i+4≤14) (outside : ¬(4<q+2 ∧ 14+q+2≤22+4)) :
    Paid 14 q i 4 22 3 16 := by
  have len : q=11 := by omega
  have positions : ∀ x : Fin 15, 2*x.val+4≤14 →
      OddNineDeparture.twin paint 14 x.val (x.val+4)=true →
      x.val=5 := by decide +kernel
  have ind : i=5 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl
  · rcases ind with rfl
    · intro V inst δ G v board;exact X14_4_11_5 board

theorem group15_3 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 15 i (i+3)=true)
    (idx : 2*i+3≤15) (outside : ¬(3<q+2 ∧ 15+q+2≤22+3)) :
    Paid 15 q i 3 22 3 16 := by
  have len : q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 16, 2*x.val+3≤15 →
      OddNineDeparture.twin paint 15 x.val (x.val+3)=true →
      x.val=0 := by decide +kernel
  have ind : i=0 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl
  · rcases ind with rfl
    · intro V inst δ G v board;exact X15_3_9_0 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X15_3_10_0 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X15_3_11_0 board

theorem group15_4 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 15 i (i+4)=true)
    (idx : 2*i+4≤15) (outside : ¬(4<q+2 ∧ 15+q+2≤22+4)) :
    Paid 15 q i 4 22 3 16 := by
  have len : q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 16, 2*x.val+4≤15 →
      OddNineDeparture.twin paint 15 x.val (x.val+4)=true →
      x.val=1 := by decide +kernel
  have ind : i=1 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl
  · rcases ind with rfl
    · intro V inst δ G v board;exact X15_4_10_1 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X15_4_11_1 board

theorem group15_5 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 15 i (i+5)=true)
    (idx : 2*i+5≤15) (outside : ¬(5<q+2 ∧ 15+q+2≤22+5)) :
    Paid 15 q i 5 22 3 16 := by
  have len : q=11 := by omega
  have positions : ∀ x : Fin 16, 2*x.val+5≤15 →
      OddNineDeparture.twin paint 15 x.val (x.val+5)=true →
      x.val=2 ∨ x.val=4 := by decide +kernel
  have ind : i=2 ∨ i=4 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X15_5_11_2 board
    · intro V inst δ G v board;exact X15_5_11_4 board

theorem group16_2 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 16 i (i+2)=true)
    (idx : 2*i+2≤16) (outside : ¬(2<q+2 ∧ 16+q+2≤22+2)) :
    Paid 16 q i 2 22 3 16 := by
  have len : q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 17, 2*x.val+2≤16 →
      OddNineDeparture.twin paint 16 x.val (x.val+2)=true →
      x.val=1 := by decide +kernel
  have ind : i=1 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl
    · intro V inst δ G v board;exact X16_2_7_1 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X16_2_8_1 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X16_2_9_1 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X16_2_10_1 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X16_2_11_1 board

theorem group16_3 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 16 i (i+3)=true)
    (idx : 2*i+3≤16) (outside : ¬(3<q+2 ∧ 16+q+2≤22+3)) :
    Paid 16 q i 3 22 3 16 := by
  have len : q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 17, 2*x.val+3≤16 →
      OddNineDeparture.twin paint 16 x.val (x.val+3)=true →
      x.val=3 := by decide +kernel
  have ind : i=3 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl
  · rcases ind with rfl
    · intro V inst δ G v board;exact X16_3_8_3 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X16_3_9_3 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X16_3_10_3 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X16_3_11_3 board

theorem group16_4 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 16 i (i+4)=true)
    (idx : 2*i+4≤16) (outside : ¬(4<q+2 ∧ 16+q+2≤22+4)) :
    Paid 16 q i 4 22 3 16 := by
  have len : q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 17, 2*x.val+4≤16 →
      OddNineDeparture.twin paint 16 x.val (x.val+4)=true →
      x.val=0 := by decide +kernel
  have ind : i=0 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl
  · rcases ind with rfl
    · intro V inst δ G v board;exact X16_4_9_0 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X16_4_10_0 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X16_4_11_0 board

theorem group16_5 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 16 i (i+5)=true)
    (idx : 2*i+5≤16) (outside : ¬(5<q+2 ∧ 16+q+2≤22+5)) :
    Paid 16 q i 5 22 3 16 := by
  have len : q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 17, 2*x.val+5≤16 →
      OddNineDeparture.twin paint 16 x.val (x.val+5)=true →
      x.val=1 ∨ x.val=2 := by decide +kernel
  have ind : i=1 ∨ i=2 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X16_5_10_1 board
    · intro V inst δ G v board;exact X16_5_10_2 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X16_5_11_1 board
    · intro V inst δ G v board;exact X16_5_11_2 board

theorem group16_6 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 16 i (i+6)=true)
    (idx : 2*i+6≤16) (outside : ¬(6<q+2 ∧ 16+q+2≤22+6)) :
    Paid 16 q i 6 22 3 16 := by
  have len : q=4 ∨ q=11 := by omega
  have positions : ∀ x : Fin 17, 2*x.val+6≤16 →
      OddNineDeparture.twin paint 16 x.val (x.val+6)=true →
      x.val=5 := by decide +kernel
  have ind : i=5 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl
  · rcases ind with rfl
    · intro V inst δ G v board;exact X16_6_4_5 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X16_6_11_5 board

theorem group17_2 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 17 i (i+2)=true)
    (idx : 2*i+2≤17) (outside : ¬(2<q+2 ∧ 17+q+2≤22+2)) :
    Paid 17 q i 2 22 3 16 := by
  have len : q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 18, 2*x.val+2≤17 →
      OddNineDeparture.twin paint 17 x.val (x.val+2)=true →
      x.val=3 := by decide +kernel
  have ind : i=3 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl
    · intro V inst δ G v board;exact X17_2_6_3 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X17_2_7_3 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X17_2_8_3 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X17_2_9_3 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X17_2_10_3 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X17_2_11_3 board

theorem group17_3 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 17 i (i+3)=true)
    (idx : 2*i+3≤17) (outside : ¬(3<q+2 ∧ 17+q+2≤22+3)) :
    Paid 17 q i 3 22 3 16 := by
  have len : q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 18, 2*x.val+3≤17 →
      OddNineDeparture.twin paint 17 x.val (x.val+3)=true →
      x.val=0 := by decide +kernel
  have ind : i=0 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl
    · intro V inst δ G v board;exact X17_3_7_0 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X17_3_8_0 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X17_3_9_0 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X17_3_10_0 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X17_3_11_0 board

theorem group17_5 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 17 i (i+5)=true)
    (idx : 2*i+5≤17) (outside : ¬(5<q+2 ∧ 17+q+2≤22+5)) :
    Paid 17 q i 5 22 3 16 := by
  have len : q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 18, 2*x.val+5≤17 →
      OddNineDeparture.twin paint 17 x.val (x.val+5)=true →
      x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=4 := by decide +kernel
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=4 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X17_5_9_0 board
    · intro V inst δ G v board;exact X17_5_9_1 board
    · intro V inst δ G v board;exact X17_5_9_2 board
    · intro V inst δ G v board;exact X17_5_9_4 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X17_5_10_0 board
    · intro V inst δ G v board;exact X17_5_10_1 board
    · intro V inst δ G v board;exact X17_5_10_2 board
    · intro V inst δ G v board;exact X17_5_10_4 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X17_5_11_0 board
    · intro V inst δ G v board;exact X17_5_11_1 board
    · intro V inst δ G v board;exact X17_5_11_2 board
    · intro V inst δ G v board;exact X17_5_11_4 board

theorem group18_2 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 18 i (i+2)=true)
    (idx : 2*i+2≤18) (outside : ¬(2<q+2 ∧ 18+q+2≤22+2)) :
    Paid 18 q i 2 22 3 16 := by
  have len : q=5 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 19, 2*x.val+2≤18 →
      OddNineDeparture.twin paint 18 x.val (x.val+2)=true →
      x.val=0 := by decide +kernel
  have ind : i=0 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl
    · intro V inst δ G v board;exact X18_2_5_0 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X18_2_6_0 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X18_2_7_0 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X18_2_8_0 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X18_2_9_0 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X18_2_10_0 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X18_2_11_0 board

theorem group18_3 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 18 i (i+3)=true)
    (idx : 2*i+3≤18) (outside : ¬(3<q+2 ∧ 18+q+2≤22+3)) :
    Paid 18 q i 3 22 3 16 := by
  have len : q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 19, 2*x.val+3≤18 →
      OddNineDeparture.twin paint 18 x.val (x.val+3)=true →
      x.val=1 ∨ x.val=2 ∨ x.val=6 := by decide +kernel
  have ind : i=1 ∨ i=2 ∨ i=6 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl|rfl
    · intro V inst δ G v board;exact X18_3_6_1 board
    · intro V inst δ G v board;exact X18_3_6_2 board
    · intro V inst δ G v board;exact X18_3_6_6 board
  · rcases ind with rfl|rfl|rfl
    · intro V inst δ G v board;exact X18_3_7_1 board
    · intro V inst δ G v board;exact X18_3_7_2 board
    · intro V inst δ G v board;exact X18_3_7_6 board
  · rcases ind with rfl|rfl|rfl
    · intro V inst δ G v board;exact X18_3_8_1 board
    · intro V inst δ G v board;exact X18_3_8_2 board
    · intro V inst δ G v board;exact X18_3_8_6 board
  · rcases ind with rfl|rfl|rfl
    · intro V inst δ G v board;exact X18_3_9_1 board
    · intro V inst δ G v board;exact X18_3_9_2 board
    · intro V inst δ G v board;exact X18_3_9_6 board
  · rcases ind with rfl|rfl|rfl
    · intro V inst δ G v board;exact X18_3_10_1 board
    · intro V inst δ G v board;exact X18_3_10_2 board
    · intro V inst δ G v board;exact X18_3_10_6 board
  · rcases ind with rfl|rfl|rfl
    · intro V inst δ G v board;exact X18_3_11_1 board
    · intro V inst δ G v board;exact X18_3_11_2 board
    · intro V inst δ G v board;exact X18_3_11_6 board

theorem group18_4 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 18 i (i+4)=true)
    (idx : 2*i+4≤18) (outside : ¬(4<q+2 ∧ 18+q+2≤22+4)) :
    Paid 18 q i 4 22 3 16 := by
  have len : q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 19, 2*x.val+4≤18 →
      OddNineDeparture.twin paint 18 x.val (x.val+4)=true →
      x.val=7 := by decide +kernel
  have ind : i=7 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl
    · intro V inst δ G v board;exact X18_4_7_7 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X18_4_8_7 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X18_4_9_7 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X18_4_10_7 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X18_4_11_7 board

theorem group18_5 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 18 i (i+5)=true)
    (idx : 2*i+5≤18) (outside : ¬(5<q+2 ∧ 18+q+2≤22+5)) :
    Paid 18 q i 5 22 3 16 := by
  have len : q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 19, 2*x.val+5≤18 →
      OddNineDeparture.twin paint 18 x.val (x.val+5)=true →
      x.val=0 ∨ x.val=3 := by decide +kernel
  have ind : i=0 ∨ i=3 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X18_5_8_0 board
    · intro V inst δ G v board;exact X18_5_8_3 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X18_5_9_0 board
    · intro V inst δ G v board;exact X18_5_9_3 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X18_5_10_0 board
    · intro V inst δ G v board;exact X18_5_10_3 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X18_5_11_0 board
    · intro V inst δ G v board;exact X18_5_11_3 board

theorem group18_6 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 18 i (i+6)=true)
    (idx : 2*i+6≤18) (outside : ¬(6<q+2 ∧ 18+q+2≤22+6)) :
    Paid 18 q i 6 22 3 16 := by
  have len : q=4 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 19, 2*x.val+6≤18 →
      OddNineDeparture.twin paint 18 x.val (x.val+6)=true →
      x.val=6 := by decide +kernel
  have ind : i=6 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl
  · rcases ind with rfl
    · intro V inst δ G v board;exact X18_6_4_6 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X18_6_9_6 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X18_6_10_6 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X18_6_11_6 board

theorem group19_3 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 19 i (i+3)=true)
    (idx : 2*i+3≤19) (outside : ¬(3<q+2 ∧ 19+q+2≤22+3)) :
    Paid 19 q i 3 22 3 16 := by
  have len : q=5 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 20, 2*x.val+3≤19 →
      OddNineDeparture.twin paint 19 x.val (x.val+3)=true →
      x.val=0 ∨ x.val=1 ∨ x.val=3 ∨ x.val=4 := by decide +kernel
  have ind : i=0 ∨ i=1 ∨ i=3 ∨ i=4 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X19_3_5_0 board
    · intro V inst δ G v board;exact X19_3_5_1 board
    · intro V inst δ G v board;exact X19_3_5_3 board
    · intro V inst δ G v board;exact X19_3_5_4 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X19_3_6_0 board
    · intro V inst δ G v board;exact X19_3_6_1 board
    · intro V inst δ G v board;exact X19_3_6_3 board
    · intro V inst δ G v board;exact X19_3_6_4 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X19_3_7_0 board
    · intro V inst δ G v board;exact X19_3_7_1 board
    · intro V inst δ G v board;exact X19_3_7_3 board
    · intro V inst δ G v board;exact X19_3_7_4 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X19_3_8_0 board
    · intro V inst δ G v board;exact X19_3_8_1 board
    · intro V inst δ G v board;exact X19_3_8_3 board
    · intro V inst δ G v board;exact X19_3_8_4 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X19_3_9_0 board
    · intro V inst δ G v board;exact X19_3_9_1 board
    · intro V inst δ G v board;exact X19_3_9_3 board
    · intro V inst δ G v board;exact X19_3_9_4 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X19_3_10_0 board
    · intro V inst δ G v board;exact X19_3_10_1 board
    · intro V inst δ G v board;exact X19_3_10_3 board
    · intro V inst δ G v board;exact X19_3_10_4 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X19_3_11_0 board
    · intro V inst δ G v board;exact X19_3_11_1 board
    · intro V inst δ G v board;exact X19_3_11_3 board
    · intro V inst δ G v board;exact X19_3_11_4 board

theorem group19_5 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 19 i (i+5)=true)
    (idx : 2*i+5≤19) (outside : ¬(5<q+2 ∧ 19+q+2≤22+5)) :
    Paid 19 q i 5 22 3 16 := by
  have len : q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 20, 2*x.val+5≤19 →
      OddNineDeparture.twin paint 19 x.val (x.val+5)=true →
      x.val=5 := by decide +kernel
  have ind : i=5 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl
    · intro V inst δ G v board;exact X19_5_7_5 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X19_5_8_5 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X19_5_9_5 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X19_5_10_5 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X19_5_11_5 board

theorem group19_6 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 19 i (i+6)=true)
    (idx : 2*i+6≤19) (outside : ¬(6<q+2 ∧ 19+q+2≤22+6)) :
    Paid 19 q i 6 22 3 16 := by
  have len : q=4 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 20, 2*x.val+6≤19 →
      OddNineDeparture.twin paint 19 x.val (x.val+6)=true →
      x.val=0 ∨ x.val=1 ∨ x.val=2 := by decide +kernel
  have ind : i=0 ∨ i=1 ∨ i=2 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl|rfl
    · intro V inst δ G v board;exact X19_6_4_0 board
    · intro V inst δ G v board;exact X19_6_4_1 board
    · intro V inst δ G v board;exact X19_6_4_2 board
  · rcases ind with rfl|rfl|rfl
    · intro V inst δ G v board;exact X19_6_8_0 board
    · intro V inst δ G v board;exact X19_6_8_1 board
    · intro V inst δ G v board;exact X19_6_8_2 board
  · rcases ind with rfl|rfl|rfl
    · intro V inst δ G v board;exact X19_6_9_0 board
    · intro V inst δ G v board;exact X19_6_9_1 board
    · intro V inst δ G v board;exact X19_6_9_2 board
  · rcases ind with rfl|rfl|rfl
    · intro V inst δ G v board;exact X19_6_10_0 board
    · intro V inst δ G v board;exact X19_6_10_1 board
    · intro V inst δ G v board;exact X19_6_10_2 board
  · rcases ind with rfl|rfl|rfl
    · intro V inst δ G v board;exact X19_6_11_0 board
    · intro V inst δ G v board;exact X19_6_11_1 board
    · intro V inst δ G v board;exact X19_6_11_2 board

theorem group20_2 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 20 i (i+2)=true)
    (idx : 2*i+2≤20) (outside : ¬(2<q+2 ∧ 20+q+2≤22+2)) :
    Paid 20 q i 2 22 3 16 := by
  have len : q=4 ∨ q=5 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 21, 2*x.val+2≤20 →
      OddNineDeparture.twin paint 20 x.val (x.val+2)=true →
      x.val=0 := by decide +kernel
  have ind : i=0 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl
    · intro V inst δ G v board;exact X20_2_4_0 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X20_2_5_0 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X20_2_6_0 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X20_2_7_0 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X20_2_8_0 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X20_2_9_0 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X20_2_10_0 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X20_2_11_0 board

theorem group20_3 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 20 i (i+3)=true)
    (idx : 2*i+3≤20) (outside : ¬(3<q+2 ∧ 20+q+2≤22+3)) :
    Paid 20 q i 3 22 3 16 := by
  have len : q=4 ∨ q=5 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 21, 2*x.val+3≤20 →
      OddNineDeparture.twin paint 20 x.val (x.val+3)=true →
      x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=5 ∨ x.val=6 ∨ x.val=7 ∨ x.val=8 := by decide +kernel
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X20_3_4_0 board
    · intro V inst δ G v board;exact X20_3_4_1 board
    · intro V inst δ G v board;exact X20_3_4_2 board
    · intro V inst δ G v board;exact X20_3_4_3 board
    · intro V inst δ G v board;exact X20_3_4_4 board
    · intro V inst δ G v board;exact X20_3_4_5 board
    · intro V inst δ G v board;exact X20_3_4_6 board
    · intro V inst δ G v board;exact X20_3_4_7 board
    · intro V inst δ G v board;exact X20_3_4_8 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X20_3_5_0 board
    · intro V inst δ G v board;exact X20_3_5_1 board
    · intro V inst δ G v board;exact X20_3_5_2 board
    · intro V inst δ G v board;exact X20_3_5_3 board
    · intro V inst δ G v board;exact X20_3_5_4 board
    · intro V inst δ G v board;exact X20_3_5_5 board
    · intro V inst δ G v board;exact X20_3_5_6 board
    · intro V inst δ G v board;exact X20_3_5_7 board
    · intro V inst δ G v board;exact X20_3_5_8 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X20_3_6_0 board
    · intro V inst δ G v board;exact X20_3_6_1 board
    · intro V inst δ G v board;exact X20_3_6_2 board
    · intro V inst δ G v board;exact X20_3_6_3 board
    · intro V inst δ G v board;exact X20_3_6_4 board
    · intro V inst δ G v board;exact X20_3_6_5 board
    · intro V inst δ G v board;exact X20_3_6_6 board
    · intro V inst δ G v board;exact X20_3_6_7 board
    · intro V inst δ G v board;exact X20_3_6_8 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X20_3_7_0 board
    · intro V inst δ G v board;exact X20_3_7_1 board
    · intro V inst δ G v board;exact X20_3_7_2 board
    · intro V inst δ G v board;exact X20_3_7_3 board
    · intro V inst δ G v board;exact X20_3_7_4 board
    · intro V inst δ G v board;exact X20_3_7_5 board
    · intro V inst δ G v board;exact X20_3_7_6 board
    · intro V inst δ G v board;exact X20_3_7_7 board
    · intro V inst δ G v board;exact X20_3_7_8 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X20_3_8_0 board
    · intro V inst δ G v board;exact X20_3_8_1 board
    · intro V inst δ G v board;exact X20_3_8_2 board
    · intro V inst δ G v board;exact X20_3_8_3 board
    · intro V inst δ G v board;exact X20_3_8_4 board
    · intro V inst δ G v board;exact X20_3_8_5 board
    · intro V inst δ G v board;exact X20_3_8_6 board
    · intro V inst δ G v board;exact X20_3_8_7 board
    · intro V inst δ G v board;exact X20_3_8_8 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X20_3_9_0 board
    · intro V inst δ G v board;exact X20_3_9_1 board
    · intro V inst δ G v board;exact X20_3_9_2 board
    · intro V inst δ G v board;exact X20_3_9_3 board
    · intro V inst δ G v board;exact X20_3_9_4 board
    · intro V inst δ G v board;exact X20_3_9_5 board
    · intro V inst δ G v board;exact X20_3_9_6 board
    · intro V inst δ G v board;exact X20_3_9_7 board
    · intro V inst δ G v board;exact X20_3_9_8 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X20_3_10_0 board
    · intro V inst δ G v board;exact X20_3_10_1 board
    · intro V inst δ G v board;exact X20_3_10_2 board
    · intro V inst δ G v board;exact X20_3_10_3 board
    · intro V inst δ G v board;exact X20_3_10_4 board
    · intro V inst δ G v board;exact X20_3_10_5 board
    · intro V inst δ G v board;exact X20_3_10_6 board
    · intro V inst δ G v board;exact X20_3_10_7 board
    · intro V inst δ G v board;exact X20_3_10_8 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X20_3_11_0 board
    · intro V inst δ G v board;exact X20_3_11_1 board
    · intro V inst δ G v board;exact X20_3_11_2 board
    · intro V inst δ G v board;exact X20_3_11_3 board
    · intro V inst δ G v board;exact X20_3_11_4 board
    · intro V inst δ G v board;exact X20_3_11_5 board
    · intro V inst δ G v board;exact X20_3_11_6 board
    · intro V inst δ G v board;exact X20_3_11_7 board
    · intro V inst δ G v board;exact X20_3_11_8 board

theorem group20_5 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 20 i (i+5)=true)
    (idx : 2*i+5≤20) (outside : ¬(5<q+2 ∧ 20+q+2≤22+5)) :
    Paid 20 q i 5 22 3 16 := by
  have len : q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 21, 2*x.val+5≤20 →
      OddNineDeparture.twin paint 20 x.val (x.val+5)=true →
      x.val=0 := by decide +kernel
  have ind : i=0 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl
    · intro V inst δ G v board;exact X20_5_6_0 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X20_5_7_0 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X20_5_8_0 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X20_5_9_0 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X20_5_10_0 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X20_5_11_0 board

theorem group20_6 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 20 i (i+6)=true)
    (idx : 2*i+6≤20) (outside : ¬(6<q+2 ∧ 20+q+2≤22+6)) :
    Paid 20 q i 6 22 3 16 := by
  have len : q=4 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 21, 2*x.val+6≤20 →
      OddNineDeparture.twin paint 20 x.val (x.val+6)=true →
      x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=6 := by decide +kernel
  have ind : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=6 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X20_6_4_1 board
    · intro V inst δ G v board;exact X20_6_4_2 board
    · intro V inst δ G v board;exact X20_6_4_3 board
    · intro V inst δ G v board;exact X20_6_4_4 board
    · intro V inst δ G v board;exact X20_6_4_6 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X20_6_7_1 board
    · intro V inst δ G v board;exact X20_6_7_2 board
    · intro V inst δ G v board;exact X20_6_7_3 board
    · intro V inst δ G v board;exact X20_6_7_4 board
    · intro V inst δ G v board;exact X20_6_7_6 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X20_6_8_1 board
    · intro V inst δ G v board;exact X20_6_8_2 board
    · intro V inst δ G v board;exact X20_6_8_3 board
    · intro V inst δ G v board;exact X20_6_8_4 board
    · intro V inst δ G v board;exact X20_6_8_6 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X20_6_9_1 board
    · intro V inst δ G v board;exact X20_6_9_2 board
    · intro V inst δ G v board;exact X20_6_9_3 board
    · intro V inst δ G v board;exact X20_6_9_4 board
    · intro V inst δ G v board;exact X20_6_9_6 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X20_6_10_1 board
    · intro V inst δ G v board;exact X20_6_10_2 board
    · intro V inst δ G v board;exact X20_6_10_3 board
    · intro V inst δ G v board;exact X20_6_10_4 board
    · intro V inst δ G v board;exact X20_6_10_6 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X20_6_11_1 board
    · intro V inst δ G v board;exact X20_6_11_2 board
    · intro V inst δ G v board;exact X20_6_11_3 board
    · intro V inst δ G v board;exact X20_6_11_4 board
    · intro V inst δ G v board;exact X20_6_11_6 board

theorem catalogue : OddFanClose.Catalogue (OddNineDeparture.Gap paint) 22 3 16 := by
  intro p q i g roof gap lo hi idx outside
  unfold OddNineDeparture.Gap at gap
  change p≤20 at roof
  have first : 12≤p := by omega
  have pos : 0<g := by omega
  have hsector : OddNineDeparture.twin paint p i (i+g)=true := by
    rcases gap with h|h|h|h|h
    · omega
    · omega
    · omega
    · omega
    exact h.2.2
  clear gap
  rcases (by omega : p=12 ∨ 13≤p) with rfl|more12
  · have filterGap : ∀ x y : Fin 13, 0<y.val → 2*x.val+y.val≤12 →
        OddNineDeparture.twin paint 12 x.val (x.val+y.val)=true →
        (y.val<6 ∧ 25≤22+y.val) ∨ False := by decide +kernel
    have step : (g<6 ∧ 25≤22+g) ∨ False :=
      filterGap ⟨i,by omega⟩ ⟨g,by omega⟩ pos idx hsector
    rcases step with easy|impossible
    · omega
    exact impossible.elim
  rcases (by omega : p=13 ∨ 14≤p) with rfl|more13
  · have filterGap : ∀ x y : Fin 14, 0<y.val → 2*x.val+y.val≤13 →
        OddNineDeparture.twin paint 13 x.val (x.val+y.val)=true →
        (y.val<6 ∧ 26≤22+y.val) ∨ False := by decide +kernel
    have step : (g<6 ∧ 26≤22+g) ∨ False :=
      filterGap ⟨i,by omega⟩ ⟨g,by omega⟩ pos idx hsector
    rcases step with easy|impossible
    · omega
    exact impossible.elim
  rcases (by omega : p=14 ∨ 15≤p) with rfl|more14
  · have filterGap : ∀ x y : Fin 15, 0<y.val → 2*x.val+y.val≤14 →
        OddNineDeparture.twin paint 14 x.val (x.val+y.val)=true →
        (y.val<6 ∧ 27≤22+y.val) ∨ y.val=2 ∨ y.val=3 ∨ y.val=4 := by decide +kernel
    have step : (g<6 ∧ 27≤22+g) ∨ g=2 ∨ g=3 ∨ g=4 :=
      filterGap ⟨i,by omega⟩ ⟨g,by omega⟩ pos idx hsector
    rcases step with easy|rfl|rfl|rfl
    · omega
    · intro V inst δ G v board;exact group14_2 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group14_3 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group14_4 lo hi hsector idx outside board
  rcases (by omega : p=15 ∨ 16≤p) with rfl|more15
  · have filterGap : ∀ x y : Fin 16, 0<y.val → 2*x.val+y.val≤15 →
        OddNineDeparture.twin paint 15 x.val (x.val+y.val)=true →
        (y.val<6 ∧ 28≤22+y.val) ∨ y.val=3 ∨ y.val=4 ∨ y.val=5 := by decide +kernel
    have step : (g<6 ∧ 28≤22+g) ∨ g=3 ∨ g=4 ∨ g=5 :=
      filterGap ⟨i,by omega⟩ ⟨g,by omega⟩ pos idx hsector
    rcases step with easy|rfl|rfl|rfl
    · omega
    · intro V inst δ G v board;exact group15_3 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group15_4 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group15_5 lo hi hsector idx outside board
  rcases (by omega : p=16 ∨ 17≤p) with rfl|more16
  · have filterGap : ∀ x y : Fin 17, 0<y.val → 2*x.val+y.val≤16 →
        OddNineDeparture.twin paint 16 x.val (x.val+y.val)=true →
        (y.val<6 ∧ 29≤22+y.val) ∨ y.val=2 ∨ y.val=3 ∨ y.val=4 ∨ y.val=5 ∨ y.val=6 := by decide +kernel
    have step : (g<6 ∧ 29≤22+g) ∨ g=2 ∨ g=3 ∨ g=4 ∨ g=5 ∨ g=6 :=
      filterGap ⟨i,by omega⟩ ⟨g,by omega⟩ pos idx hsector
    rcases step with easy|rfl|rfl|rfl|rfl|rfl
    · omega
    · intro V inst δ G v board;exact group16_2 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group16_3 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group16_4 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group16_5 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group16_6 lo hi hsector idx outside board
  rcases (by omega : p=17 ∨ 18≤p) with rfl|more17
  · have filterGap : ∀ x y : Fin 18, 0<y.val → 2*x.val+y.val≤17 →
        OddNineDeparture.twin paint 17 x.val (x.val+y.val)=true →
        (y.val<6 ∧ 30≤22+y.val) ∨ y.val=2 ∨ y.val=3 ∨ y.val=5 := by decide +kernel
    have step : (g<6 ∧ 30≤22+g) ∨ g=2 ∨ g=3 ∨ g=5 :=
      filterGap ⟨i,by omega⟩ ⟨g,by omega⟩ pos idx hsector
    rcases step with easy|rfl|rfl|rfl
    · omega
    · intro V inst δ G v board;exact group17_2 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group17_3 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group17_5 lo hi hsector idx outside board
  rcases (by omega : p=18 ∨ 19≤p) with rfl|more18
  · have filterGap : ∀ x y : Fin 19, 0<y.val → 2*x.val+y.val≤18 →
        OddNineDeparture.twin paint 18 x.val (x.val+y.val)=true →
        (y.val<6 ∧ 31≤22+y.val) ∨ y.val=2 ∨ y.val=3 ∨ y.val=4 ∨ y.val=5 ∨ y.val=6 := by decide +kernel
    have step : (g<6 ∧ 31≤22+g) ∨ g=2 ∨ g=3 ∨ g=4 ∨ g=5 ∨ g=6 :=
      filterGap ⟨i,by omega⟩ ⟨g,by omega⟩ pos idx hsector
    rcases step with easy|rfl|rfl|rfl|rfl|rfl
    · omega
    · intro V inst δ G v board;exact group18_2 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group18_3 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group18_4 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group18_5 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group18_6 lo hi hsector idx outside board
  rcases (by omega : p=19 ∨ 20≤p) with rfl|more19
  · have filterGap : ∀ x y : Fin 20, 0<y.val → 2*x.val+y.val≤19 →
        OddNineDeparture.twin paint 19 x.val (x.val+y.val)=true →
        (y.val<6 ∧ 32≤22+y.val) ∨ y.val=3 ∨ y.val=5 ∨ y.val=6 := by decide +kernel
    have step : (g<6 ∧ 32≤22+g) ∨ g=3 ∨ g=5 ∨ g=6 :=
      filterGap ⟨i,by omega⟩ ⟨g,by omega⟩ pos idx hsector
    rcases step with easy|rfl|rfl|rfl
    · omega
    · intro V inst δ G v board;exact group19_3 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group19_5 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group19_6 lo hi hsector idx outside board
  rcases (by omega : p=20 ∨ 21≤p) with rfl|more20
  · have filterGap : ∀ x y : Fin 21, 0<y.val → 2*x.val+y.val≤20 →
        OddNineDeparture.twin paint 20 x.val (x.val+y.val)=true →
        (y.val<6 ∧ 33≤22+y.val) ∨ y.val=2 ∨ y.val=3 ∨ y.val=5 ∨ y.val=6 := by decide +kernel
    have step : (g<6 ∧ 33≤22+g) ∨ g=2 ∨ g=3 ∨ g=5 ∨ g=6 :=
      filterGap ⟨i,by omega⟩ ⟨g,by omega⟩ pos idx hsector
    rcases step with easy|rfl|rfl|rfl|rfl
    · omega
    · intro V inst δ G v board;exact group20_2 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group20_3 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group20_5 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group20_6 lo hi hsector idx outside board
  omega

#print axioms catalogue
end Erdos556External.C23Plans
