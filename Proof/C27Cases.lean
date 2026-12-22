module
import all OddNineDeparture
import all OddFanEngine
import all C27PlansBase00
import all C27PlansBase01
import all C27PlansBase02
import all C27PlansBase03
import all C27PlansBase04
import all C27PlansBase05
import all C27PlansExtra00
import all C27PlansExtra01
import all C27PlansExtra02

namespace Erdos556External.C27Plans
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
    if p=14 then 29479253083784 else
    if p=15 then 275769857705608 else
    if p=16 then 394396907874320 else
    if p=17 then 3157348546275344 else
    if p=18 then 25241202769537040 else
    if p=19 then 201439040272614416 else
    if p=20 then 1611496449810908176 else
    if p=21 then 12891974957126927376 else
    if p=22 then 103135734250439459856 else
    if p=23 then 825085901027219620880 else
    if p=24 then 6596394753283278832656 else
    0
  ⟨(codes >>> (3*i))%8, by omega⟩

theorem group16_2 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 16 i (i+2)=true)
    (idx : 2*i+2≤16) (outside : ¬(2<q+2 ∧ 16+q+2≤26+2)) :
    Paid 16 q i 2 26 7 18 := by
  have len : q=11 := by omega
  have positions : ∀ x : Fin 17, 2*x.val+2≤16 →
      OddNineDeparture.twin paint 16 x.val (x.val+2)=true →
      x.val=0 := by decide +kernel
  have ind : i=0 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl
  · rcases ind with rfl
    · intro V inst δ G v board;exact X16_2_11_0 board

theorem group17_2 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 17 i (i+2)=true)
    (idx : 2*i+2≤17) (outside : ¬(2<q+2 ∧ 17+q+2≤26+2)) :
    Paid 17 q i 2 26 7 18 := by
  have len : q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 18, 2*x.val+2≤17 →
      OddNineDeparture.twin paint 17 x.val (x.val+2)=true →
      x.val=0 := by decide +kernel
  have ind : i=0 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl
  · rcases ind with rfl
    · intro V inst δ G v board;exact X17_2_10_0 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X17_2_11_0 board

theorem group17_3 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 17 i (i+3)=true)
    (idx : 2*i+3≤17) (outside : ¬(3<q+2 ∧ 17+q+2≤26+3)) :
    Paid 17 q i 3 26 7 18 := by
  have len : q=11 := by omega
  have positions : ∀ x : Fin 18, 2*x.val+3≤17 →
      OddNineDeparture.twin paint 17 x.val (x.val+3)=true →
      x.val=2 := by decide +kernel
  have ind : i=2 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl
  · rcases ind with rfl
    · intro V inst δ G v board;exact X17_3_11_2 board

theorem group18_2 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 18 i (i+2)=true)
    (idx : 2*i+2≤18) (outside : ¬(2<q+2 ∧ 18+q+2≤26+2)) :
    Paid 18 q i 2 26 7 18 := by
  have len : q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 19, 2*x.val+2≤18 →
      OddNineDeparture.twin paint 18 x.val (x.val+2)=true →
      x.val=0 ∨ x.val=4 := by decide +kernel
  have ind : i=0 ∨ i=4 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X18_2_9_0 board
    · intro V inst δ G v board;exact X18_2_9_4 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X18_2_10_0 board
    · intro V inst δ G v board;exact X18_2_10_4 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X18_2_11_0 board
    · intro V inst δ G v board;exact X18_2_11_4 board

theorem group18_3 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 18 i (i+3)=true)
    (idx : 2*i+3≤18) (outside : ¬(3<q+2 ∧ 18+q+2≤26+3)) :
    Paid 18 q i 3 26 7 18 := by
  have len : q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 19, 2*x.val+3≤18 →
      OddNineDeparture.twin paint 18 x.val (x.val+3)=true →
      x.val=1 ∨ x.val=2 := by decide +kernel
  have ind : i=1 ∨ i=2 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X18_3_10_1 board
    · intro V inst δ G v board;exact X18_3_10_2 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X18_3_11_1 board
    · intro V inst δ G v board;exact X18_3_11_2 board

theorem group18_4 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 18 i (i+4)=true)
    (idx : 2*i+4≤18) (outside : ¬(4<q+2 ∧ 18+q+2≤26+4)) :
    Paid 18 q i 4 26 7 18 := by
  have len : q=11 := by omega
  have positions : ∀ x : Fin 19, 2*x.val+4≤18 →
      OddNineDeparture.twin paint 18 x.val (x.val+4)=true →
      x.val=7 := by decide +kernel
  have ind : i=7 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl
  · rcases ind with rfl
    · intro V inst δ G v board;exact X18_4_11_7 board

theorem group19_2 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 19 i (i+2)=true)
    (idx : 2*i+2≤19) (outside : ¬(2<q+2 ∧ 19+q+2≤26+2)) :
    Paid 19 q i 2 26 7 18 := by
  have len : q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 20, 2*x.val+2≤19 →
      OddNineDeparture.twin paint 19 x.val (x.val+2)=true →
      x.val=0 ∨ x.val=1 := by decide +kernel
  have ind : i=0 ∨ i=1 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X19_2_8_0 board
    · intro V inst δ G v board;exact X19_2_8_1 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X19_2_9_0 board
    · intro V inst δ G v board;exact X19_2_9_1 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X19_2_10_0 board
    · intro V inst δ G v board;exact X19_2_10_1 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X19_2_11_0 board
    · intro V inst δ G v board;exact X19_2_11_1 board

theorem group19_3 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 19 i (i+3)=true)
    (idx : 2*i+3≤19) (outside : ¬(3<q+2 ∧ 19+q+2≤26+3)) :
    Paid 19 q i 3 26 7 18 := by
  have len : q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 20, 2*x.val+3≤19 →
      OddNineDeparture.twin paint 19 x.val (x.val+3)=true →
      x.val=2 := by decide +kernel
  have ind : i=2 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl
  · rcases ind with rfl
    · intro V inst δ G v board;exact X19_3_9_2 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X19_3_10_2 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X19_3_11_2 board

theorem group19_4 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 19 i (i+4)=true)
    (idx : 2*i+4≤19) (outside : ¬(4<q+2 ∧ 19+q+2≤26+4)) :
    Paid 19 q i 4 26 7 18 := by
  have len : q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 20, 2*x.val+4≤19 →
      OddNineDeparture.twin paint 19 x.val (x.val+4)=true →
      x.val=3 := by decide +kernel
  have ind : i=3 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl
  · rcases ind with rfl
    · intro V inst δ G v board;exact X19_4_10_3 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X19_4_11_3 board

theorem group19_5 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 19 i (i+5)=true)
    (idx : 2*i+5≤19) (outside : ¬(5<q+2 ∧ 19+q+2≤26+5)) :
    Paid 19 q i 5 26 7 18 := by
  have len : q=11 := by omega
  have positions : ∀ x : Fin 20, 2*x.val+5≤19 →
      OddNineDeparture.twin paint 19 x.val (x.val+5)=true →
      x.val=0 ∨ x.val=4 ∨ x.val=6 := by decide +kernel
  have ind : i=0 ∨ i=4 ∨ i=6 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl
  · rcases ind with rfl|rfl|rfl
    · intro V inst δ G v board;exact X19_5_11_0 board
    · intro V inst δ G v board;exact X19_5_11_4 board
    · intro V inst δ G v board;exact X19_5_11_6 board

theorem group19_6 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 19 i (i+6)=true)
    (idx : 2*i+6≤19) (outside : ¬(6<q+2 ∧ 19+q+2≤26+6)) :
    Paid 19 q i 6 26 7 18 := by
  have len : q=4 := by omega
  have positions : ∀ x : Fin 20, 2*x.val+6≤19 →
      OddNineDeparture.twin paint 19 x.val (x.val+6)=true →
      x.val=1 := by decide +kernel
  have ind : i=1 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl
  · rcases ind with rfl
    · intro V inst δ G v board;exact X19_6_4_1 board

theorem group20_2 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 20 i (i+2)=true)
    (idx : 2*i+2≤20) (outside : ¬(2<q+2 ∧ 20+q+2≤26+2)) :
    Paid 20 q i 2 26 7 18 := by
  have len : q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 21, 2*x.val+2≤20 →
      OddNineDeparture.twin paint 20 x.val (x.val+2)=true →
      x.val=0 ∨ x.val=1 := by decide +kernel
  have ind : i=0 ∨ i=1 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X20_2_7_0 board
    · intro V inst δ G v board;exact X20_2_7_1 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X20_2_8_0 board
    · intro V inst δ G v board;exact X20_2_8_1 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X20_2_9_0 board
    · intro V inst δ G v board;exact X20_2_9_1 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X20_2_10_0 board
    · intro V inst δ G v board;exact X20_2_10_1 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X20_2_11_0 board
    · intro V inst δ G v board;exact X20_2_11_1 board

theorem group20_3 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 20 i (i+3)=true)
    (idx : 2*i+3≤20) (outside : ¬(3<q+2 ∧ 20+q+2≤26+3)) :
    Paid 20 q i 3 26 7 18 := by
  have len : q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 21, 2*x.val+3≤20 →
      OddNineDeparture.twin paint 20 x.val (x.val+3)=true →
      x.val=2 ∨ x.val=3 ∨ x.val=7 := by decide +kernel
  have ind : i=2 ∨ i=3 ∨ i=7 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl|rfl
    · intro V inst δ G v board;exact X20_3_8_2 board
    · intro V inst δ G v board;exact X20_3_8_3 board
    · intro V inst δ G v board;exact X20_3_8_7 board
  · rcases ind with rfl|rfl|rfl
    · intro V inst δ G v board;exact X20_3_9_2 board
    · intro V inst δ G v board;exact X20_3_9_3 board
    · intro V inst δ G v board;exact X20_3_9_7 board
  · rcases ind with rfl|rfl|rfl
    · intro V inst δ G v board;exact X20_3_10_2 board
    · intro V inst δ G v board;exact X20_3_10_3 board
    · intro V inst δ G v board;exact X20_3_10_7 board
  · rcases ind with rfl|rfl|rfl
    · intro V inst δ G v board;exact X20_3_11_2 board
    · intro V inst δ G v board;exact X20_3_11_3 board
    · intro V inst δ G v board;exact X20_3_11_7 board

theorem group20_4 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 20 i (i+4)=true)
    (idx : 2*i+4≤20) (outside : ¬(4<q+2 ∧ 20+q+2≤26+4)) :
    Paid 20 q i 4 26 7 18 := by
  have len : q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 21, 2*x.val+4≤20 →
      OddNineDeparture.twin paint 20 x.val (x.val+4)=true →
      x.val=8 := by decide +kernel
  have ind : i=8 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl
  · rcases ind with rfl
    · intro V inst δ G v board;exact X20_4_9_8 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X20_4_10_8 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X20_4_11_8 board

theorem group20_5 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 20 i (i+5)=true)
    (idx : 2*i+5≤20) (outside : ¬(5<q+2 ∧ 20+q+2≤26+5)) :
    Paid 20 q i 5 26 7 18 := by
  have len : q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 21, 2*x.val+5≤20 →
      OddNineDeparture.twin paint 20 x.val (x.val+5)=true →
      x.val=0 ∨ x.val=1 ∨ x.val=4 := by decide +kernel
  have ind : i=0 ∨ i=1 ∨ i=4 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl
  · rcases ind with rfl|rfl|rfl
    · intro V inst δ G v board;exact X20_5_10_0 board
    · intro V inst δ G v board;exact X20_5_10_1 board
    · intro V inst δ G v board;exact X20_5_10_4 board
  · rcases ind with rfl|rfl|rfl
    · intro V inst δ G v board;exact X20_5_11_0 board
    · intro V inst δ G v board;exact X20_5_11_1 board
    · intro V inst δ G v board;exact X20_5_11_4 board

theorem group20_6 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 20 i (i+6)=true)
    (idx : 2*i+6≤20) (outside : ¬(6<q+2 ∧ 20+q+2≤26+6)) :
    Paid 20 q i 6 26 7 18 := by
  have len : q=4 ∨ q=11 := by omega
  have positions : ∀ x : Fin 21, 2*x.val+6≤20 →
      OddNineDeparture.twin paint 20 x.val (x.val+6)=true →
      x.val=7 := by decide +kernel
  have ind : i=7 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl
  · rcases ind with rfl
    · intro V inst δ G v board;exact X20_6_4_7 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X20_6_11_7 board

theorem group21_2 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 21 i (i+2)=true)
    (idx : 2*i+2≤21) (outside : ¬(2<q+2 ∧ 21+q+2≤26+2)) :
    Paid 21 q i 2 26 7 18 := by
  have len : q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 22, 2*x.val+2≤21 →
      OddNineDeparture.twin paint 21 x.val (x.val+2)=true →
      x.val=0 ∨ x.val=1 ∨ x.val=8 := by decide +kernel
  have ind : i=0 ∨ i=1 ∨ i=8 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl|rfl
    · intro V inst δ G v board;exact X21_2_6_0 board
    · intro V inst δ G v board;exact X21_2_6_1 board
    · intro V inst δ G v board;exact X21_2_6_8 board
  · rcases ind with rfl|rfl|rfl
    · intro V inst δ G v board;exact X21_2_7_0 board
    · intro V inst δ G v board;exact X21_2_7_1 board
    · intro V inst δ G v board;exact X21_2_7_8 board
  · rcases ind with rfl|rfl|rfl
    · intro V inst δ G v board;exact X21_2_8_0 board
    · intro V inst δ G v board;exact X21_2_8_1 board
    · intro V inst δ G v board;exact X21_2_8_8 board
  · rcases ind with rfl|rfl|rfl
    · intro V inst δ G v board;exact X21_2_9_0 board
    · intro V inst δ G v board;exact X21_2_9_1 board
    · intro V inst δ G v board;exact X21_2_9_8 board
  · rcases ind with rfl|rfl|rfl
    · intro V inst δ G v board;exact X21_2_10_0 board
    · intro V inst δ G v board;exact X21_2_10_1 board
    · intro V inst δ G v board;exact X21_2_10_8 board
  · rcases ind with rfl|rfl|rfl
    · intro V inst δ G v board;exact X21_2_11_0 board
    · intro V inst δ G v board;exact X21_2_11_1 board
    · intro V inst δ G v board;exact X21_2_11_8 board

theorem group21_3 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 21 i (i+3)=true)
    (idx : 2*i+3≤21) (outside : ¬(3<q+2 ∧ 21+q+2≤26+3)) :
    Paid 21 q i 3 26 7 18 := by
  have len : q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 22, 2*x.val+3≤21 →
      OddNineDeparture.twin paint 21 x.val (x.val+3)=true →
      x.val=2 ∨ x.val=3 := by decide +kernel
  have ind : i=2 ∨ i=3 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X21_3_7_2 board
    · intro V inst δ G v board;exact X21_3_7_3 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X21_3_8_2 board
    · intro V inst δ G v board;exact X21_3_8_3 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X21_3_9_2 board
    · intro V inst δ G v board;exact X21_3_9_3 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X21_3_10_2 board
    · intro V inst δ G v board;exact X21_3_10_3 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X21_3_11_2 board
    · intro V inst δ G v board;exact X21_3_11_3 board

theorem group21_4 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 21 i (i+4)=true)
    (idx : 2*i+4≤21) (outside : ¬(4<q+2 ∧ 21+q+2≤26+4)) :
    Paid 21 q i 4 26 7 18 := by
  have len : q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 22, 2*x.val+4≤21 →
      OddNineDeparture.twin paint 21 x.val (x.val+4)=true →
      x.val=4 := by decide +kernel
  have ind : i=4 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl
  · rcases ind with rfl
    · intro V inst δ G v board;exact X21_4_8_4 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X21_4_9_4 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X21_4_10_4 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X21_4_11_4 board

theorem group21_5 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 21 i (i+5)=true)
    (idx : 2*i+5≤21) (outside : ¬(5<q+2 ∧ 21+q+2≤26+5)) :
    Paid 21 q i 5 26 7 18 := by
  have len : q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 22, 2*x.val+5≤21 →
      OddNineDeparture.twin paint 21 x.val (x.val+5)=true →
      x.val=0 ∨ x.val=1 ∨ x.val=7 := by decide +kernel
  have ind : i=0 ∨ i=1 ∨ i=7 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl
  · rcases ind with rfl|rfl|rfl
    · intro V inst δ G v board;exact X21_5_9_0 board
    · intro V inst δ G v board;exact X21_5_9_1 board
    · intro V inst δ G v board;exact X21_5_9_7 board
  · rcases ind with rfl|rfl|rfl
    · intro V inst δ G v board;exact X21_5_10_0 board
    · intro V inst δ G v board;exact X21_5_10_1 board
    · intro V inst δ G v board;exact X21_5_10_7 board
  · rcases ind with rfl|rfl|rfl
    · intro V inst δ G v board;exact X21_5_11_0 board
    · intro V inst δ G v board;exact X21_5_11_1 board
    · intro V inst δ G v board;exact X21_5_11_7 board

theorem group21_6 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 21 i (i+6)=true)
    (idx : 2*i+6≤21) (outside : ¬(6<q+2 ∧ 21+q+2≤26+6)) :
    Paid 21 q i 6 26 7 18 := by
  have len : q=4 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 22, 2*x.val+6≤21 →
      OddNineDeparture.twin paint 21 x.val (x.val+6)=true →
      x.val=4 := by decide +kernel
  have ind : i=4 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl
  · rcases ind with rfl
    · intro V inst δ G v board;exact X21_6_4_4 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X21_6_10_4 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X21_6_11_4 board

theorem group22_2 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 22 i (i+2)=true)
    (idx : 2*i+2≤22) (outside : ¬(2<q+2 ∧ 22+q+2≤26+2)) :
    Paid 22 q i 2 26 7 18 := by
  have len : q=5 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 23, 2*x.val+2≤22 →
      OddNineDeparture.twin paint 22 x.val (x.val+2)=true →
      x.val=0 ∨ x.val=1 := by decide +kernel
  have ind : i=0 ∨ i=1 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X22_2_5_0 board
    · intro V inst δ G v board;exact X22_2_5_1 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X22_2_6_0 board
    · intro V inst δ G v board;exact X22_2_6_1 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X22_2_7_0 board
    · intro V inst δ G v board;exact X22_2_7_1 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X22_2_8_0 board
    · intro V inst δ G v board;exact X22_2_8_1 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X22_2_9_0 board
    · intro V inst δ G v board;exact X22_2_9_1 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X22_2_10_0 board
    · intro V inst δ G v board;exact X22_2_10_1 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X22_2_11_0 board
    · intro V inst δ G v board;exact X22_2_11_1 board

theorem group22_3 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 22 i (i+3)=true)
    (idx : 2*i+3≤22) (outside : ¬(3<q+2 ∧ 22+q+2≤26+3)) :
    Paid 22 q i 3 26 7 18 := by
  have len : q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 23, 2*x.val+3≤22 →
      OddNineDeparture.twin paint 22 x.val (x.val+3)=true →
      x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=7 ∨ x.val=8 := by decide +kernel
  have ind : i=2 ∨ i=3 ∨ i=4 ∨ i=7 ∨ i=8 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X22_3_6_2 board
    · intro V inst δ G v board;exact X22_3_6_3 board
    · intro V inst δ G v board;exact X22_3_6_4 board
    · intro V inst δ G v board;exact X22_3_6_7 board
    · intro V inst δ G v board;exact X22_3_6_8 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X22_3_7_2 board
    · intro V inst δ G v board;exact X22_3_7_3 board
    · intro V inst δ G v board;exact X22_3_7_4 board
    · intro V inst δ G v board;exact X22_3_7_7 board
    · intro V inst δ G v board;exact X22_3_7_8 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X22_3_8_2 board
    · intro V inst δ G v board;exact X22_3_8_3 board
    · intro V inst δ G v board;exact X22_3_8_4 board
    · intro V inst δ G v board;exact X22_3_8_7 board
    · intro V inst δ G v board;exact X22_3_8_8 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X22_3_9_2 board
    · intro V inst δ G v board;exact X22_3_9_3 board
    · intro V inst δ G v board;exact X22_3_9_4 board
    · intro V inst δ G v board;exact X22_3_9_7 board
    · intro V inst δ G v board;exact X22_3_9_8 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X22_3_10_2 board
    · intro V inst δ G v board;exact X22_3_10_3 board
    · intro V inst δ G v board;exact X22_3_10_4 board
    · intro V inst δ G v board;exact X22_3_10_7 board
    · intro V inst δ G v board;exact X22_3_10_8 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X22_3_11_2 board
    · intro V inst δ G v board;exact X22_3_11_3 board
    · intro V inst δ G v board;exact X22_3_11_4 board
    · intro V inst δ G v board;exact X22_3_11_7 board
    · intro V inst δ G v board;exact X22_3_11_8 board

theorem group22_4 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 22 i (i+4)=true)
    (idx : 2*i+4≤22) (outside : ¬(4<q+2 ∧ 22+q+2≤26+4)) :
    Paid 22 q i 4 26 7 18 := by
  have len : q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 23, 2*x.val+4≤22 →
      OddNineDeparture.twin paint 22 x.val (x.val+4)=true →
      x.val=9 := by decide +kernel
  have ind : i=9 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl
    · intro V inst δ G v board;exact X22_4_7_9 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X22_4_8_9 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X22_4_9_9 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X22_4_10_9 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X22_4_11_9 board

theorem group22_5 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 22 i (i+5)=true)
    (idx : 2*i+5≤22) (outside : ¬(5<q+2 ∧ 22+q+2≤26+5)) :
    Paid 22 q i 5 26 7 18 := by
  have len : q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 23, 2*x.val+5≤22 →
      OddNineDeparture.twin paint 22 x.val (x.val+5)=true →
      x.val=0 ∨ x.val=1 := by decide +kernel
  have ind : i=0 ∨ i=1 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X22_5_8_0 board
    · intro V inst δ G v board;exact X22_5_8_1 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X22_5_9_0 board
    · intro V inst δ G v board;exact X22_5_9_1 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X22_5_10_0 board
    · intro V inst δ G v board;exact X22_5_10_1 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X22_5_11_0 board
    · intro V inst δ G v board;exact X22_5_11_1 board

theorem group22_6 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 22 i (i+6)=true)
    (idx : 2*i+6≤22) (outside : ¬(6<q+2 ∧ 22+q+2≤26+6)) :
    Paid 22 q i 6 26 7 18 := by
  have len : q=4 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 23, 2*x.val+6≤22 →
      OddNineDeparture.twin paint 22 x.val (x.val+6)=true →
      x.val=4 ∨ x.val=8 := by decide +kernel
  have ind : i=4 ∨ i=8 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X22_6_4_4 board
    · intro V inst δ G v board;exact X22_6_4_8 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X22_6_9_4 board
    · intro V inst δ G v board;exact X22_6_9_8 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X22_6_10_4 board
    · intro V inst δ G v board;exact X22_6_10_8 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X22_6_11_4 board
    · intro V inst δ G v board;exact X22_6_11_8 board

theorem group23_2 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 23 i (i+2)=true)
    (idx : 2*i+2≤23) (outside : ¬(2<q+2 ∧ 23+q+2≤26+2)) :
    Paid 23 q i 2 26 7 18 := by
  have len : q=4 ∨ q=5 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 24, 2*x.val+2≤23 →
      OddNineDeparture.twin paint 23 x.val (x.val+2)=true →
      x.val=0 ∨ x.val=1 ∨ x.val=7 ∨ x.val=10 := by decide +kernel
  have ind : i=0 ∨ i=1 ∨ i=7 ∨ i=10 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X23_2_4_0 board
    · intro V inst δ G v board;exact X23_2_4_1 board
    · intro V inst δ G v board;exact X23_2_4_7 board
    · intro V inst δ G v board;exact X23_2_4_10 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X23_2_5_0 board
    · intro V inst δ G v board;exact X23_2_5_1 board
    · intro V inst δ G v board;exact X23_2_5_7 board
    · intro V inst δ G v board;exact X23_2_5_10 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X23_2_6_0 board
    · intro V inst δ G v board;exact X23_2_6_1 board
    · intro V inst δ G v board;exact X23_2_6_7 board
    · intro V inst δ G v board;exact X23_2_6_10 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X23_2_7_0 board
    · intro V inst δ G v board;exact X23_2_7_1 board
    · intro V inst δ G v board;exact X23_2_7_7 board
    · intro V inst δ G v board;exact X23_2_7_10 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X23_2_8_0 board
    · intro V inst δ G v board;exact X23_2_8_1 board
    · intro V inst δ G v board;exact X23_2_8_7 board
    · intro V inst δ G v board;exact X23_2_8_10 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X23_2_9_0 board
    · intro V inst δ G v board;exact X23_2_9_1 board
    · intro V inst δ G v board;exact X23_2_9_7 board
    · intro V inst δ G v board;exact X23_2_9_10 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X23_2_10_0 board
    · intro V inst δ G v board;exact X23_2_10_1 board
    · intro V inst δ G v board;exact X23_2_10_7 board
    · intro V inst δ G v board;exact X23_2_10_10 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X23_2_11_0 board
    · intro V inst δ G v board;exact X23_2_11_1 board
    · intro V inst δ G v board;exact X23_2_11_7 board
    · intro V inst δ G v board;exact X23_2_11_10 board

theorem group23_3 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 23 i (i+3)=true)
    (idx : 2*i+3≤23) (outside : ¬(3<q+2 ∧ 23+q+2≤26+3)) :
    Paid 23 q i 3 26 7 18 := by
  have len : q=5 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 24, 2*x.val+3≤23 →
      OddNineDeparture.twin paint 23 x.val (x.val+3)=true →
      x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=8 := by decide +kernel
  have ind : i=2 ∨ i=3 ∨ i=4 ∨ i=8 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X23_3_5_2 board
    · intro V inst δ G v board;exact X23_3_5_3 board
    · intro V inst δ G v board;exact X23_3_5_4 board
    · intro V inst δ G v board;exact X23_3_5_8 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X23_3_6_2 board
    · intro V inst δ G v board;exact X23_3_6_3 board
    · intro V inst δ G v board;exact X23_3_6_4 board
    · intro V inst δ G v board;exact X23_3_6_8 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X23_3_7_2 board
    · intro V inst δ G v board;exact X23_3_7_3 board
    · intro V inst δ G v board;exact X23_3_7_4 board
    · intro V inst δ G v board;exact X23_3_7_8 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X23_3_8_2 board
    · intro V inst δ G v board;exact X23_3_8_3 board
    · intro V inst δ G v board;exact X23_3_8_4 board
    · intro V inst δ G v board;exact X23_3_8_8 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X23_3_9_2 board
    · intro V inst δ G v board;exact X23_3_9_3 board
    · intro V inst δ G v board;exact X23_3_9_4 board
    · intro V inst δ G v board;exact X23_3_9_8 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X23_3_10_2 board
    · intro V inst δ G v board;exact X23_3_10_3 board
    · intro V inst δ G v board;exact X23_3_10_4 board
    · intro V inst δ G v board;exact X23_3_10_8 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X23_3_11_2 board
    · intro V inst δ G v board;exact X23_3_11_3 board
    · intro V inst δ G v board;exact X23_3_11_4 board
    · intro V inst δ G v board;exact X23_3_11_8 board

theorem group23_5 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 23 i (i+5)=true)
    (idx : 2*i+5≤23) (outside : ¬(5<q+2 ∧ 23+q+2≤26+5)) :
    Paid 23 q i 5 26 7 18 := by
  have len : q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 24, 2*x.val+5≤23 →
      OddNineDeparture.twin paint 23 x.val (x.val+5)=true →
      x.val=0 ∨ x.val=1 ∨ x.val=4 ∨ x.val=8 := by decide +kernel
  have ind : i=0 ∨ i=1 ∨ i=4 ∨ i=8 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X23_5_7_0 board
    · intro V inst δ G v board;exact X23_5_7_1 board
    · intro V inst δ G v board;exact X23_5_7_4 board
    · intro V inst δ G v board;exact X23_5_7_8 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X23_5_8_0 board
    · intro V inst δ G v board;exact X23_5_8_1 board
    · intro V inst δ G v board;exact X23_5_8_4 board
    · intro V inst δ G v board;exact X23_5_8_8 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X23_5_9_0 board
    · intro V inst δ G v board;exact X23_5_9_1 board
    · intro V inst δ G v board;exact X23_5_9_4 board
    · intro V inst δ G v board;exact X23_5_9_8 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X23_5_10_0 board
    · intro V inst δ G v board;exact X23_5_10_1 board
    · intro V inst δ G v board;exact X23_5_10_4 board
    · intro V inst δ G v board;exact X23_5_10_8 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X23_5_11_0 board
    · intro V inst δ G v board;exact X23_5_11_1 board
    · intro V inst δ G v board;exact X23_5_11_4 board
    · intro V inst δ G v board;exact X23_5_11_8 board

theorem group24_2 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 24 i (i+2)=true)
    (idx : 2*i+2≤24) (outside : ¬(2<q+2 ∧ 24+q+2≤26+2)) :
    Paid 24 q i 2 26 7 18 := by
  have len : q=4 ∨ q=5 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 25, 2*x.val+2≤24 →
      OddNineDeparture.twin paint 24 x.val (x.val+2)=true →
      x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=5 ∨ x.val=6 := by decide +kernel
  have ind : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=5 ∨ i=6 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X24_2_4_0 board
    · intro V inst δ G v board;exact X24_2_4_1 board
    · intro V inst δ G v board;exact X24_2_4_2 board
    · intro V inst δ G v board;exact X24_2_4_3 board
    · intro V inst δ G v board;exact X24_2_4_5 board
    · intro V inst δ G v board;exact X24_2_4_6 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X24_2_5_0 board
    · intro V inst δ G v board;exact X24_2_5_1 board
    · intro V inst δ G v board;exact X24_2_5_2 board
    · intro V inst δ G v board;exact X24_2_5_3 board
    · intro V inst δ G v board;exact X24_2_5_5 board
    · intro V inst δ G v board;exact X24_2_5_6 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X24_2_6_0 board
    · intro V inst δ G v board;exact X24_2_6_1 board
    · intro V inst δ G v board;exact X24_2_6_2 board
    · intro V inst δ G v board;exact X24_2_6_3 board
    · intro V inst δ G v board;exact X24_2_6_5 board
    · intro V inst δ G v board;exact X24_2_6_6 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X24_2_7_0 board
    · intro V inst δ G v board;exact X24_2_7_1 board
    · intro V inst δ G v board;exact X24_2_7_2 board
    · intro V inst δ G v board;exact X24_2_7_3 board
    · intro V inst δ G v board;exact X24_2_7_5 board
    · intro V inst δ G v board;exact X24_2_7_6 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X24_2_8_0 board
    · intro V inst δ G v board;exact X24_2_8_1 board
    · intro V inst δ G v board;exact X24_2_8_2 board
    · intro V inst δ G v board;exact X24_2_8_3 board
    · intro V inst δ G v board;exact X24_2_8_5 board
    · intro V inst δ G v board;exact X24_2_8_6 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X24_2_9_0 board
    · intro V inst δ G v board;exact X24_2_9_1 board
    · intro V inst δ G v board;exact X24_2_9_2 board
    · intro V inst δ G v board;exact X24_2_9_3 board
    · intro V inst δ G v board;exact X24_2_9_5 board
    · intro V inst δ G v board;exact X24_2_9_6 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X24_2_10_0 board
    · intro V inst δ G v board;exact X24_2_10_1 board
    · intro V inst δ G v board;exact X24_2_10_2 board
    · intro V inst δ G v board;exact X24_2_10_3 board
    · intro V inst δ G v board;exact X24_2_10_5 board
    · intro V inst δ G v board;exact X24_2_10_6 board
  · rcases ind with rfl|rfl|rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X24_2_11_0 board
    · intro V inst δ G v board;exact X24_2_11_1 board
    · intro V inst δ G v board;exact X24_2_11_2 board
    · intro V inst δ G v board;exact X24_2_11_3 board
    · intro V inst δ G v board;exact X24_2_11_5 board
    · intro V inst δ G v board;exact X24_2_11_6 board

theorem group24_3 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 24 i (i+3)=true)
    (idx : 2*i+3≤24) (outside : ¬(3<q+2 ∧ 24+q+2≤26+3)) :
    Paid 24 q i 3 26 7 18 := by
  have len : q=4 ∨ q=5 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 25, 2*x.val+3≤24 →
      OddNineDeparture.twin paint 24 x.val (x.val+3)=true →
      x.val=8 ∨ x.val=9 := by decide +kernel
  have ind : i=8 ∨ i=9 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X24_3_4_8 board
    · intro V inst δ G v board;exact X24_3_4_9 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X24_3_5_8 board
    · intro V inst δ G v board;exact X24_3_5_9 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X24_3_6_8 board
    · intro V inst δ G v board;exact X24_3_6_9 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X24_3_7_8 board
    · intro V inst δ G v board;exact X24_3_7_9 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X24_3_8_8 board
    · intro V inst δ G v board;exact X24_3_8_9 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X24_3_9_8 board
    · intro V inst δ G v board;exact X24_3_9_9 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X24_3_10_8 board
    · intro V inst δ G v board;exact X24_3_10_9 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X24_3_11_8 board
    · intro V inst δ G v board;exact X24_3_11_9 board

theorem group24_4 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 24 i (i+4)=true)
    (idx : 2*i+4≤24) (outside : ¬(4<q+2 ∧ 24+q+2≤26+4)) :
    Paid 24 q i 4 26 7 18 := by
  have len : q=5 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 25, 2*x.val+4≤24 →
      OddNineDeparture.twin paint 24 x.val (x.val+4)=true →
      x.val=0 ∨ x.val=1 ∨ x.val=3 ∨ x.val=10 := by decide +kernel
  have ind : i=0 ∨ i=1 ∨ i=3 ∨ i=10 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X24_4_5_0 board
    · intro V inst δ G v board;exact X24_4_5_1 board
    · intro V inst δ G v board;exact X24_4_5_3 board
    · intro V inst δ G v board;exact X24_4_5_10 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X24_4_6_0 board
    · intro V inst δ G v board;exact X24_4_6_1 board
    · intro V inst δ G v board;exact X24_4_6_3 board
    · intro V inst δ G v board;exact X24_4_6_10 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X24_4_7_0 board
    · intro V inst δ G v board;exact X24_4_7_1 board
    · intro V inst δ G v board;exact X24_4_7_3 board
    · intro V inst δ G v board;exact X24_4_7_10 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X24_4_8_0 board
    · intro V inst δ G v board;exact X24_4_8_1 board
    · intro V inst δ G v board;exact X24_4_8_3 board
    · intro V inst δ G v board;exact X24_4_8_10 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X24_4_9_0 board
    · intro V inst δ G v board;exact X24_4_9_1 board
    · intro V inst δ G v board;exact X24_4_9_3 board
    · intro V inst δ G v board;exact X24_4_9_10 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X24_4_10_0 board
    · intro V inst δ G v board;exact X24_4_10_1 board
    · intro V inst δ G v board;exact X24_4_10_3 board
    · intro V inst δ G v board;exact X24_4_10_10 board
  · rcases ind with rfl|rfl|rfl|rfl
    · intro V inst δ G v board;exact X24_4_11_0 board
    · intro V inst δ G v board;exact X24_4_11_1 board
    · intro V inst δ G v board;exact X24_4_11_3 board
    · intro V inst δ G v board;exact X24_4_11_10 board

theorem group24_5 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 24 i (i+5)=true)
    (idx : 2*i+5≤24) (outside : ¬(5<q+2 ∧ 24+q+2≤26+5)) :
    Paid 24 q i 5 26 7 18 := by
  have len : q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 25, 2*x.val+5≤24 →
      OddNineDeparture.twin paint 24 x.val (x.val+5)=true →
      x.val=6 := by decide +kernel
  have ind : i=6 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl
    · intro V inst δ G v board;exact X24_5_6_6 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X24_5_7_6 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X24_5_8_6 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X24_5_9_6 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X24_5_10_6 board
  · rcases ind with rfl
    · intro V inst δ G v board;exact X24_5_11_6 board

theorem group24_6 {q i : Nat} (lo : 4≤q) (hi : q≤11)
    (hsector : OddNineDeparture.twin paint 24 i (i+6)=true)
    (idx : 2*i+6≤24) (outside : ¬(6<q+2 ∧ 24+q+2≤26+6)) :
    Paid 24 q i 6 26 7 18 := by
  have len : q=4 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
  have positions : ∀ x : Fin 25, 2*x.val+6≤24 →
      OddNineDeparture.twin paint 24 x.val (x.val+6)=true →
      x.val=1 ∨ x.val=9 := by decide +kernel
  have ind : i=1 ∨ i=9 :=
    positions ⟨i,by omega⟩ idx hsector
  rcases len with rfl|rfl|rfl|rfl|rfl|rfl
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X24_6_4_1 board
    · intro V inst δ G v board;exact X24_6_4_9 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X24_6_7_1 board
    · intro V inst δ G v board;exact X24_6_7_9 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X24_6_8_1 board
    · intro V inst δ G v board;exact X24_6_8_9 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X24_6_9_1 board
    · intro V inst δ G v board;exact X24_6_9_9 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X24_6_10_1 board
    · intro V inst δ G v board;exact X24_6_10_9 board
  · rcases ind with rfl|rfl
    · intro V inst δ G v board;exact X24_6_11_1 board
    · intro V inst δ G v board;exact X24_6_11_9 board

theorem catalogue : OddFanClose.Catalogue (OddNineDeparture.Gap paint) 26 7 18 := by
  intro p q i g roof gap lo hi idx outside
  unfold OddNineDeparture.Gap at gap
  change p≤24 at roof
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
        (y.val<6 ∧ 25≤26+y.val) ∨ False := by decide +kernel
    have step : (g<6 ∧ 25≤26+g) ∨ False :=
      filterGap ⟨i,by omega⟩ ⟨g,by omega⟩ pos idx hsector
    rcases step with easy|impossible
    · omega
    exact impossible.elim
  rcases (by omega : p=13 ∨ 14≤p) with rfl|more13
  · have filterGap : ∀ x y : Fin 14, 0<y.val → 2*x.val+y.val≤13 →
        OddNineDeparture.twin paint 13 x.val (x.val+y.val)=true →
        (y.val<6 ∧ 26≤26+y.val) ∨ False := by decide +kernel
    have step : (g<6 ∧ 26≤26+g) ∨ False :=
      filterGap ⟨i,by omega⟩ ⟨g,by omega⟩ pos idx hsector
    rcases step with easy|impossible
    · omega
    exact impossible.elim
  rcases (by omega : p=14 ∨ 15≤p) with rfl|more14
  · have filterGap : ∀ x y : Fin 15, 0<y.val → 2*x.val+y.val≤14 →
        OddNineDeparture.twin paint 14 x.val (x.val+y.val)=true →
        (y.val<6 ∧ 27≤26+y.val) ∨ False := by decide +kernel
    have step : (g<6 ∧ 27≤26+g) ∨ False :=
      filterGap ⟨i,by omega⟩ ⟨g,by omega⟩ pos idx hsector
    rcases step with easy|impossible
    · omega
    exact impossible.elim
  rcases (by omega : p=15 ∨ 16≤p) with rfl|more15
  · have filterGap : ∀ x y : Fin 16, 0<y.val → 2*x.val+y.val≤15 →
        OddNineDeparture.twin paint 15 x.val (x.val+y.val)=true →
        (y.val<6 ∧ 28≤26+y.val) ∨ False := by decide +kernel
    have step : (g<6 ∧ 28≤26+g) ∨ False :=
      filterGap ⟨i,by omega⟩ ⟨g,by omega⟩ pos idx hsector
    rcases step with easy|impossible
    · omega
    exact impossible.elim
  rcases (by omega : p=16 ∨ 17≤p) with rfl|more16
  · have filterGap : ∀ x y : Fin 17, 0<y.val → 2*x.val+y.val≤16 →
        OddNineDeparture.twin paint 16 x.val (x.val+y.val)=true →
        (y.val<6 ∧ 29≤26+y.val) ∨ y.val=2 := by decide +kernel
    have step : (g<6 ∧ 29≤26+g) ∨ g=2 :=
      filterGap ⟨i,by omega⟩ ⟨g,by omega⟩ pos idx hsector
    rcases step with easy|rfl
    · omega
    · intro V inst δ G v board;exact group16_2 lo hi hsector idx outside board
  rcases (by omega : p=17 ∨ 18≤p) with rfl|more17
  · have filterGap : ∀ x y : Fin 18, 0<y.val → 2*x.val+y.val≤17 →
        OddNineDeparture.twin paint 17 x.val (x.val+y.val)=true →
        (y.val<6 ∧ 30≤26+y.val) ∨ y.val=2 ∨ y.val=3 := by decide +kernel
    have step : (g<6 ∧ 30≤26+g) ∨ g=2 ∨ g=3 :=
      filterGap ⟨i,by omega⟩ ⟨g,by omega⟩ pos idx hsector
    rcases step with easy|rfl|rfl
    · omega
    · intro V inst δ G v board;exact group17_2 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group17_3 lo hi hsector idx outside board
  rcases (by omega : p=18 ∨ 19≤p) with rfl|more18
  · have filterGap : ∀ x y : Fin 19, 0<y.val → 2*x.val+y.val≤18 →
        OddNineDeparture.twin paint 18 x.val (x.val+y.val)=true →
        (y.val<6 ∧ 31≤26+y.val) ∨ y.val=2 ∨ y.val=3 ∨ y.val=4 := by decide +kernel
    have step : (g<6 ∧ 31≤26+g) ∨ g=2 ∨ g=3 ∨ g=4 :=
      filterGap ⟨i,by omega⟩ ⟨g,by omega⟩ pos idx hsector
    rcases step with easy|rfl|rfl|rfl
    · omega
    · intro V inst δ G v board;exact group18_2 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group18_3 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group18_4 lo hi hsector idx outside board
  rcases (by omega : p=19 ∨ 20≤p) with rfl|more19
  · have filterGap : ∀ x y : Fin 20, 0<y.val → 2*x.val+y.val≤19 →
        OddNineDeparture.twin paint 19 x.val (x.val+y.val)=true →
        (y.val<6 ∧ 32≤26+y.val) ∨ y.val=2 ∨ y.val=3 ∨ y.val=4 ∨ y.val=5 ∨ y.val=6 := by decide +kernel
    have step : (g<6 ∧ 32≤26+g) ∨ g=2 ∨ g=3 ∨ g=4 ∨ g=5 ∨ g=6 :=
      filterGap ⟨i,by omega⟩ ⟨g,by omega⟩ pos idx hsector
    rcases step with easy|rfl|rfl|rfl|rfl|rfl
    · omega
    · intro V inst δ G v board;exact group19_2 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group19_3 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group19_4 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group19_5 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group19_6 lo hi hsector idx outside board
  rcases (by omega : p=20 ∨ 21≤p) with rfl|more20
  · have filterGap : ∀ x y : Fin 21, 0<y.val → 2*x.val+y.val≤20 →
        OddNineDeparture.twin paint 20 x.val (x.val+y.val)=true →
        (y.val<6 ∧ 33≤26+y.val) ∨ y.val=2 ∨ y.val=3 ∨ y.val=4 ∨ y.val=5 ∨ y.val=6 := by decide +kernel
    have step : (g<6 ∧ 33≤26+g) ∨ g=2 ∨ g=3 ∨ g=4 ∨ g=5 ∨ g=6 :=
      filterGap ⟨i,by omega⟩ ⟨g,by omega⟩ pos idx hsector
    rcases step with easy|rfl|rfl|rfl|rfl|rfl
    · omega
    · intro V inst δ G v board;exact group20_2 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group20_3 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group20_4 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group20_5 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group20_6 lo hi hsector idx outside board
  rcases (by omega : p=21 ∨ 22≤p) with rfl|more21
  · have filterGap : ∀ x y : Fin 22, 0<y.val → 2*x.val+y.val≤21 →
        OddNineDeparture.twin paint 21 x.val (x.val+y.val)=true →
        (y.val<6 ∧ 34≤26+y.val) ∨ y.val=2 ∨ y.val=3 ∨ y.val=4 ∨ y.val=5 ∨ y.val=6 := by decide +kernel
    have step : (g<6 ∧ 34≤26+g) ∨ g=2 ∨ g=3 ∨ g=4 ∨ g=5 ∨ g=6 :=
      filterGap ⟨i,by omega⟩ ⟨g,by omega⟩ pos idx hsector
    rcases step with easy|rfl|rfl|rfl|rfl|rfl
    · omega
    · intro V inst δ G v board;exact group21_2 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group21_3 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group21_4 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group21_5 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group21_6 lo hi hsector idx outside board
  rcases (by omega : p=22 ∨ 23≤p) with rfl|more22
  · have filterGap : ∀ x y : Fin 23, 0<y.val → 2*x.val+y.val≤22 →
        OddNineDeparture.twin paint 22 x.val (x.val+y.val)=true →
        (y.val<6 ∧ 35≤26+y.val) ∨ y.val=2 ∨ y.val=3 ∨ y.val=4 ∨ y.val=5 ∨ y.val=6 := by decide +kernel
    have step : (g<6 ∧ 35≤26+g) ∨ g=2 ∨ g=3 ∨ g=4 ∨ g=5 ∨ g=6 :=
      filterGap ⟨i,by omega⟩ ⟨g,by omega⟩ pos idx hsector
    rcases step with easy|rfl|rfl|rfl|rfl|rfl
    · omega
    · intro V inst δ G v board;exact group22_2 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group22_3 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group22_4 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group22_5 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group22_6 lo hi hsector idx outside board
  rcases (by omega : p=23 ∨ 24≤p) with rfl|more23
  · have filterGap : ∀ x y : Fin 24, 0<y.val → 2*x.val+y.val≤23 →
        OddNineDeparture.twin paint 23 x.val (x.val+y.val)=true →
        (y.val<6 ∧ 36≤26+y.val) ∨ y.val=2 ∨ y.val=3 ∨ y.val=5 := by decide +kernel
    have step : (g<6 ∧ 36≤26+g) ∨ g=2 ∨ g=3 ∨ g=5 :=
      filterGap ⟨i,by omega⟩ ⟨g,by omega⟩ pos idx hsector
    rcases step with easy|rfl|rfl|rfl
    · omega
    · intro V inst δ G v board;exact group23_2 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group23_3 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group23_5 lo hi hsector idx outside board
  rcases (by omega : p=24 ∨ 25≤p) with rfl|more24
  · have filterGap : ∀ x y : Fin 25, 0<y.val → 2*x.val+y.val≤24 →
        OddNineDeparture.twin paint 24 x.val (x.val+y.val)=true →
        (y.val<6 ∧ 37≤26+y.val) ∨ y.val=2 ∨ y.val=3 ∨ y.val=4 ∨ y.val=5 ∨ y.val=6 := by decide +kernel
    have step : (g<6 ∧ 37≤26+g) ∨ g=2 ∨ g=3 ∨ g=4 ∨ g=5 ∨ g=6 :=
      filterGap ⟨i,by omega⟩ ⟨g,by omega⟩ pos idx hsector
    rcases step with easy|rfl|rfl|rfl|rfl|rfl
    · omega
    · intro V inst δ G v board;exact group24_2 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group24_3 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group24_4 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group24_5 lo hi hsector idx outside board
    · intro V inst δ G v board;exact group24_6 lo hi hsector idx outside board
  omega

#print axioms catalogue
end Erdos556External.C27Plans
