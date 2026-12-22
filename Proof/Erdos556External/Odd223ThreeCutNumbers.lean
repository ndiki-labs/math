module
import all Erdos556External.Odd112OrderedSeparator
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini, private. The original three-side test is
recovered from the ordered anchored pairs after the finite check. -/
namespace Erdos556External.Odd223ThreeCutNumbers

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def row (i : Nat) : Bool :=
  (List.range 31).all (Odd112OrderedSeparator.threeOrdered 111 (445+i))

private theorem block_0 : FiniteBooleanRows.slice 445 8 row 0=true := by decide +kernel
#check block_0

private theorem block_1 : FiniteBooleanRows.slice 445 8 row 1=true := by decide +kernel

private theorem block_2 : FiniteBooleanRows.slice 445 8 row 2=true := by decide +kernel

private theorem block_3 : FiniteBooleanRows.slice 445 8 row 3=true := by decide +kernel

private theorem block_4 : FiniteBooleanRows.slice 445 8 row 4=true := by decide +kernel

private theorem block_5 : FiniteBooleanRows.slice 445 8 row 5=true := by decide +kernel

private theorem block_6 : FiniteBooleanRows.slice 445 8 row 6=true := by decide +kernel

private theorem block_7 : FiniteBooleanRows.slice 445 8 row 7=true := by decide +kernel

private theorem block_8 : FiniteBooleanRows.slice 445 8 row 8=true := by decide +kernel
#check block_8

private theorem block_9 : FiniteBooleanRows.slice 445 8 row 9=true := by decide +kernel

private theorem block_10 : FiniteBooleanRows.slice 445 8 row 10=true := by decide +kernel

private theorem block_11 : FiniteBooleanRows.slice 445 8 row 11=true := by decide +kernel

private theorem block_12 : FiniteBooleanRows.slice 445 8 row 12=true := by decide +kernel

private theorem block_13 : FiniteBooleanRows.slice 445 8 row 13=true := by decide +kernel

private theorem block_14 : FiniteBooleanRows.slice 445 8 row 14=true := by decide +kernel

private theorem block_15 : FiniteBooleanRows.slice 445 8 row 15=true := by decide +kernel

private theorem block_16 : FiniteBooleanRows.slice 445 8 row 16=true := by decide +kernel
#check block_16

private theorem block_17 : FiniteBooleanRows.slice 445 8 row 17=true := by decide +kernel

private theorem block_18 : FiniteBooleanRows.slice 445 8 row 18=true := by decide +kernel

private theorem block_19 : FiniteBooleanRows.slice 445 8 row 19=true := by decide +kernel

private theorem block_20 : FiniteBooleanRows.slice 445 8 row 20=true := by decide +kernel

private theorem block_21 : FiniteBooleanRows.slice 445 8 row 21=true := by decide +kernel

private theorem block_22 : FiniteBooleanRows.slice 445 8 row 22=true := by decide +kernel

private theorem block_23 : FiniteBooleanRows.slice 445 8 row 23=true := by decide +kernel

private theorem block_24 : FiniteBooleanRows.slice 445 8 row 24=true := by decide +kernel
#check block_24

private theorem block_25 : FiniteBooleanRows.slice 445 8 row 25=true := by decide +kernel

private theorem block_26 : FiniteBooleanRows.slice 445 8 row 26=true := by decide +kernel

private theorem block_27 : FiniteBooleanRows.slice 445 8 row 27=true := by decide +kernel

private theorem block_28 : FiniteBooleanRows.slice 445 8 row 28=true := by decide +kernel

private theorem block_29 : FiniteBooleanRows.slice 445 8 row 29=true := by decide +kernel

private theorem block_30 : FiniteBooleanRows.slice 445 8 row 30=true := by decide +kernel

private theorem block_31 : FiniteBooleanRows.slice 445 8 row 31=true := by decide +kernel

private theorem block_32 : FiniteBooleanRows.slice 445 8 row 32=true := by decide +kernel
#check block_32

private theorem block_33 : FiniteBooleanRows.slice 445 8 row 33=true := by decide +kernel

private theorem block_34 : FiniteBooleanRows.slice 445 8 row 34=true := by decide +kernel

private theorem block_35 : FiniteBooleanRows.slice 445 8 row 35=true := by decide +kernel

private theorem block_36 : FiniteBooleanRows.slice 445 8 row 36=true := by decide +kernel

private theorem block_37 : FiniteBooleanRows.slice 445 8 row 37=true := by decide +kernel

private theorem block_38 : FiniteBooleanRows.slice 445 8 row 38=true := by decide +kernel

private theorem block_39 : FiniteBooleanRows.slice 445 8 row 39=true := by decide +kernel

private theorem block_40 : FiniteBooleanRows.slice 445 8 row 40=true := by decide +kernel
#check block_40

private theorem block_41 : FiniteBooleanRows.slice 445 8 row 41=true := by decide +kernel

private theorem block_42 : FiniteBooleanRows.slice 445 8 row 42=true := by decide +kernel

private theorem block_43 : FiniteBooleanRows.slice 445 8 row 43=true := by decide +kernel

private theorem block_44 : FiniteBooleanRows.slice 445 8 row 44=true := by decide +kernel

private theorem block_45 : FiniteBooleanRows.slice 445 8 row 45=true := by decide +kernel

private theorem block_46 : FiniteBooleanRows.slice 445 8 row 46=true := by decide +kernel

private theorem block_47 : FiniteBooleanRows.slice 445 8 row 47=true := by decide +kernel

private theorem block_48 : FiniteBooleanRows.slice 445 8 row 48=true := by decide +kernel
#check block_48

private theorem block_49 : FiniteBooleanRows.slice 445 8 row 49=true := by decide +kernel

private theorem block_50 : FiniteBooleanRows.slice 445 8 row 50=true := by decide +kernel

private theorem block_51 : FiniteBooleanRows.slice 445 8 row 51=true := by decide +kernel

private theorem block_52 : FiniteBooleanRows.slice 445 8 row 52=true := by decide +kernel

private theorem block_53 : FiniteBooleanRows.slice 445 8 row 53=true := by decide +kernel

private theorem block_54 : FiniteBooleanRows.slice 445 8 row 54=true := by decide +kernel

private theorem block_55 : FiniteBooleanRows.slice 445 8 row 55=true := by decide +kernel

theorem checked : Odd112SeparatorExecutable.checkThree 111=true := by
  apply Odd112OrderedSeparator.all_three_of_ordered
  change (List.range 445).all row=true
  apply FiniteBooleanRows.of_slices (width := 8) (by decide)
  intro i valid
  change i<56 at valid
  have alternatives : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨ i=28 ∨ i=29 ∨ i=30 ∨ i=31 ∨ i=32 ∨ i=33 ∨ i=34 ∨ i=35 ∨ i=36 ∨ i=37 ∨ i=38 ∨ i=39 ∨ i=40 ∨ i=41 ∨ i=42 ∨ i=43 ∨ i=44 ∨ i=45 ∨ i=46 ∨ i=47 ∨ i=48 ∨ i=49 ∨ i=50 ∨ i=51 ∨ i=52 ∨ i=53 ∨ i=54 ∨ i=55 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_0
  · exact block_1
  · exact block_2
  · exact block_3
  · exact block_4
  · exact block_5
  · exact block_6
  · exact block_7
  · exact block_8
  · exact block_9
  · exact block_10
  · exact block_11
  · exact block_12
  · exact block_13
  · exact block_14
  · exact block_15
  · exact block_16
  · exact block_17
  · exact block_18
  · exact block_19
  · exact block_20
  · exact block_21
  · exact block_22
  · exact block_23
  · exact block_24
  · exact block_25
  · exact block_26
  · exact block_27
  · exact block_28
  · exact block_29
  · exact block_30
  · exact block_31
  · exact block_32
  · exact block_33
  · exact block_34
  · exact block_35
  · exact block_36
  · exact block_37
  · exact block_38
  · exact block_39
  · exact block_40
  · exact block_41
  · exact block_42
  · exact block_43
  · exact block_44
  · exact block_45
  · exact block_46
  · exact block_47
  · exact block_48
  · exact block_49
  · exact block_50
  · exact block_51
  · exact block_52
  · exact block_53
  · exact block_54
  · exact block_55

#print axioms checked
end Erdos556External.Odd223ThreeCutNumbers
