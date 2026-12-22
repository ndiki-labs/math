module
import all Erdos556External.Odd104TwoCutCertificate
import all Erdos556External.Range209Odd104TripleCertificate
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini, private. Every row of the verified two- and
three-component bounded checks is replayed in a disjoint slice. -/
namespace Erdos556External.Range209OddFinite209Rows110
open FiniteBooleanRows
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private def two (i : Nat) : Bool :=
  (List.range 30).all (Odd104TwoCutCertificate.row 110 (441+i))

private def three (i : Nat) : Bool :=
  (List.range 31).all (Range209Odd104TripleCertificate.row 110 (441+i))

private def row (i : Nat) : Bool := two i && three i

private theorem chunk_0 : slice 441 8 row 0=true := by decide +kernel
#check chunk_0

private theorem chunk_1 : slice 441 8 row 1=true := by decide +kernel

private theorem chunk_2 : slice 441 8 row 2=true := by decide +kernel

private theorem chunk_3 : slice 441 8 row 3=true := by decide +kernel

private theorem chunk_4 : slice 441 8 row 4=true := by decide +kernel

private theorem chunk_5 : slice 441 8 row 5=true := by decide +kernel

private theorem chunk_6 : slice 441 8 row 6=true := by decide +kernel

private theorem chunk_7 : slice 441 8 row 7=true := by decide +kernel

private theorem chunk_8 : slice 441 8 row 8=true := by decide +kernel
#check chunk_8

private theorem chunk_9 : slice 441 8 row 9=true := by decide +kernel

private theorem chunk_10 : slice 441 8 row 10=true := by decide +kernel

private theorem chunk_11 : slice 441 8 row 11=true := by decide +kernel

private theorem chunk_12 : slice 441 8 row 12=true := by decide +kernel

private theorem chunk_13 : slice 441 8 row 13=true := by decide +kernel

private theorem chunk_14 : slice 441 8 row 14=true := by decide +kernel

private theorem chunk_15 : slice 441 8 row 15=true := by decide +kernel

private theorem chunk_16 : slice 441 8 row 16=true := by decide +kernel
#check chunk_16

private theorem chunk_17 : slice 441 8 row 17=true := by decide +kernel

private theorem chunk_18 : slice 441 8 row 18=true := by decide +kernel

private theorem chunk_19 : slice 441 8 row 19=true := by decide +kernel

private theorem chunk_20 : slice 441 8 row 20=true := by decide +kernel

private theorem chunk_21 : slice 441 8 row 21=true := by decide +kernel

private theorem chunk_22 : slice 441 8 row 22=true := by decide +kernel

private theorem chunk_23 : slice 441 8 row 23=true := by decide +kernel

private theorem chunk_24 : slice 441 8 row 24=true := by decide +kernel
#check chunk_24

private theorem chunk_25 : slice 441 8 row 25=true := by decide +kernel

private theorem chunk_26 : slice 441 8 row 26=true := by decide +kernel

private theorem chunk_27 : slice 441 8 row 27=true := by decide +kernel

private theorem chunk_28 : slice 441 8 row 28=true := by decide +kernel

private theorem chunk_29 : slice 441 8 row 29=true := by decide +kernel

private theorem chunk_30 : slice 441 8 row 30=true := by decide +kernel

private theorem chunk_31 : slice 441 8 row 31=true := by decide +kernel

private theorem chunk_32 : slice 441 8 row 32=true := by decide +kernel
#check chunk_32

private theorem chunk_33 : slice 441 8 row 33=true := by decide +kernel

private theorem chunk_34 : slice 441 8 row 34=true := by decide +kernel

private theorem chunk_35 : slice 441 8 row 35=true := by decide +kernel

private theorem chunk_36 : slice 441 8 row 36=true := by decide +kernel

private theorem chunk_37 : slice 441 8 row 37=true := by decide +kernel

private theorem chunk_38 : slice 441 8 row 38=true := by decide +kernel

private theorem chunk_39 : slice 441 8 row 39=true := by decide +kernel

private theorem chunk_40 : slice 441 8 row 40=true := by decide +kernel
#check chunk_40

private theorem chunk_41 : slice 441 8 row 41=true := by decide +kernel

private theorem chunk_42 : slice 441 8 row 42=true := by decide +kernel

private theorem chunk_43 : slice 441 8 row 43=true := by decide +kernel

private theorem chunk_44 : slice 441 8 row 44=true := by decide +kernel

private theorem chunk_45 : slice 441 8 row 45=true := by decide +kernel

private theorem chunk_46 : slice 441 8 row 46=true := by decide +kernel

private theorem chunk_47 : slice 441 8 row 47=true := by decide +kernel

private theorem chunk_48 : slice 441 8 row 48=true := by decide +kernel
#check chunk_48

private theorem chunk_49 : slice 441 8 row 49=true := by decide +kernel

private theorem chunk_50 : slice 441 8 row 50=true := by decide +kernel

private theorem chunk_51 : slice 441 8 row 51=true := by decide +kernel

private theorem chunk_52 : slice 441 8 row 52=true := by decide +kernel

private theorem chunk_53 : slice 441 8 row 53=true := by decide +kernel

private theorem chunk_54 : slice 441 8 row 54=true := by decide +kernel

private theorem chunk_55 : slice 441 8 row 55=true := by decide +kernel


private theorem allRows : (List.range 441).all row=true := by
  apply of_slices (width:=8) (by decide)
  intro i inside
  change i<56 at inside
  have slots : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨ i=28 ∨ i=29 ∨ i=30 ∨ i=31 ∨ i=32 ∨ i=33 ∨ i=34 ∨ i=35 ∨ i=36 ∨ i=37 ∨ i=38 ∨ i=39 ∨ i=40 ∨ i=41 ∨ i=42 ∨ i=43 ∨ i=44 ∨ i=45 ∨ i=46 ∨ i=47 ∨ i=48 ∨ i=49 ∨ i=50 ∨ i=51 ∨ i=52 ∨ i=53 ∨ i=54 ∨ i=55 := by omega
  rcases slots with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chunk_0
  · exact chunk_1
  · exact chunk_2
  · exact chunk_3
  · exact chunk_4
  · exact chunk_5
  · exact chunk_6
  · exact chunk_7
  · exact chunk_8
  · exact chunk_9
  · exact chunk_10
  · exact chunk_11
  · exact chunk_12
  · exact chunk_13
  · exact chunk_14
  · exact chunk_15
  · exact chunk_16
  · exact chunk_17
  · exact chunk_18
  · exact chunk_19
  · exact chunk_20
  · exact chunk_21
  · exact chunk_22
  · exact chunk_23
  · exact chunk_24
  · exact chunk_25
  · exact chunk_26
  · exact chunk_27
  · exact chunk_28
  · exact chunk_29
  · exact chunk_30
  · exact chunk_31
  · exact chunk_32
  · exact chunk_33
  · exact chunk_34
  · exact chunk_35
  · exact chunk_36
  · exact chunk_37
  · exact chunk_38
  · exact chunk_39
  · exact chunk_40
  · exact chunk_41
  · exact chunk_42
  · exact chunk_43
  · exact chunk_44
  · exact chunk_45
  · exact chunk_46
  · exact chunk_47
  · exact chunk_48
  · exact chunk_49
  · exact chunk_50
  · exact chunk_51
  · exact chunk_52
  · exact chunk_53
  · exact chunk_54
  · exact chunk_55

theorem checked : (Odd104TwoCutCertificate.verify 110 && Range209Odd104TripleCertificate.verify 110)=true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · change (List.range 441).all two=true
    exact List.all_eq_true.mpr (fun i hi=>(Bool.and_eq_true_iff.mp (List.all_eq_true.mp allRows i hi)).1)
  change (List.range 441).all three=true
  exact List.all_eq_true.mpr (fun i hi=>(Bool.and_eq_true_iff.mp (List.all_eq_true.mp allRows i hi)).2)

#print axioms checked
end Erdos556External.Range209OddFinite209Rows110
