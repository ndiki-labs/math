module
import all Erdos556External.OddFiniteBand225
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini, private. Check every row of this half-length in
bounded slices and use the kernel-checked coverage theorem. -/
namespace Erdos556External.OddFinite225Rows127
open OddFiniteBand225 FiniteBooleanRows
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private def twoRow (i : Nat) : Bool :=
  (List.range 30).all (Odd123TwoCutCheck.row 127 (509+i))

private def threeRow (i : Nat) : Bool :=
  let s := 509+i
  (Odd123TripleCheck.anchors 127 s).all (fun a=>(Odd123TripleCheck.anchors 127 s).all (fun b=>Odd123TripleCheck.check 127 s a b))

private def row (i : Nat) : Bool := twoRow i && threeRow i

private theorem slice_0 : slice 509 8 row 0=true := by decide +kernel
#check slice_0

private theorem slice_1 : slice 509 8 row 1=true := by decide +kernel

private theorem slice_2 : slice 509 8 row 2=true := by decide +kernel

private theorem slice_3 : slice 509 8 row 3=true := by decide +kernel

private theorem slice_4 : slice 509 8 row 4=true := by decide +kernel

private theorem slice_5 : slice 509 8 row 5=true := by decide +kernel

private theorem slice_6 : slice 509 8 row 6=true := by decide +kernel

private theorem slice_7 : slice 509 8 row 7=true := by decide +kernel

private theorem slice_8 : slice 509 8 row 8=true := by decide +kernel
#check slice_8

private theorem slice_9 : slice 509 8 row 9=true := by decide +kernel

private theorem slice_10 : slice 509 8 row 10=true := by decide +kernel

private theorem slice_11 : slice 509 8 row 11=true := by decide +kernel

private theorem slice_12 : slice 509 8 row 12=true := by decide +kernel

private theorem slice_13 : slice 509 8 row 13=true := by decide +kernel

private theorem slice_14 : slice 509 8 row 14=true := by decide +kernel

private theorem slice_15 : slice 509 8 row 15=true := by decide +kernel

private theorem slice_16 : slice 509 8 row 16=true := by decide +kernel
#check slice_16

private theorem slice_17 : slice 509 8 row 17=true := by decide +kernel

private theorem slice_18 : slice 509 8 row 18=true := by decide +kernel

private theorem slice_19 : slice 509 8 row 19=true := by decide +kernel

private theorem slice_20 : slice 509 8 row 20=true := by decide +kernel

private theorem slice_21 : slice 509 8 row 21=true := by decide +kernel

private theorem slice_22 : slice 509 8 row 22=true := by decide +kernel

private theorem slice_23 : slice 509 8 row 23=true := by decide +kernel

private theorem slice_24 : slice 509 8 row 24=true := by decide +kernel
#check slice_24

private theorem slice_25 : slice 509 8 row 25=true := by decide +kernel

private theorem slice_26 : slice 509 8 row 26=true := by decide +kernel

private theorem slice_27 : slice 509 8 row 27=true := by decide +kernel

private theorem slice_28 : slice 509 8 row 28=true := by decide +kernel

private theorem slice_29 : slice 509 8 row 29=true := by decide +kernel

private theorem slice_30 : slice 509 8 row 30=true := by decide +kernel

private theorem slice_31 : slice 509 8 row 31=true := by decide +kernel

private theorem slice_32 : slice 509 8 row 32=true := by decide +kernel
#check slice_32

private theorem slice_33 : slice 509 8 row 33=true := by decide +kernel

private theorem slice_34 : slice 509 8 row 34=true := by decide +kernel

private theorem slice_35 : slice 509 8 row 35=true := by decide +kernel

private theorem slice_36 : slice 509 8 row 36=true := by decide +kernel

private theorem slice_37 : slice 509 8 row 37=true := by decide +kernel

private theorem slice_38 : slice 509 8 row 38=true := by decide +kernel

private theorem slice_39 : slice 509 8 row 39=true := by decide +kernel

private theorem slice_40 : slice 509 8 row 40=true := by decide +kernel
#check slice_40

private theorem slice_41 : slice 509 8 row 41=true := by decide +kernel

private theorem slice_42 : slice 509 8 row 42=true := by decide +kernel

private theorem slice_43 : slice 509 8 row 43=true := by decide +kernel

private theorem slice_44 : slice 509 8 row 44=true := by decide +kernel

private theorem slice_45 : slice 509 8 row 45=true := by decide +kernel

private theorem slice_46 : slice 509 8 row 46=true := by decide +kernel

private theorem slice_47 : slice 509 8 row 47=true := by decide +kernel

private theorem slice_48 : slice 509 8 row 48=true := by decide +kernel
#check slice_48

private theorem slice_49 : slice 509 8 row 49=true := by decide +kernel

private theorem slice_50 : slice 509 8 row 50=true := by decide +kernel

private theorem slice_51 : slice 509 8 row 51=true := by decide +kernel

private theorem slice_52 : slice 509 8 row 52=true := by decide +kernel

private theorem slice_53 : slice 509 8 row 53=true := by decide +kernel

private theorem slice_54 : slice 509 8 row 54=true := by decide +kernel

private theorem slice_55 : slice 509 8 row 55=true := by decide +kernel

private theorem slice_56 : slice 509 8 row 56=true := by decide +kernel
#check slice_56

private theorem slice_57 : slice 509 8 row 57=true := by decide +kernel

private theorem slice_58 : slice 509 8 row 58=true := by decide +kernel

private theorem slice_59 : slice 509 8 row 59=true := by decide +kernel

private theorem slice_60 : slice 509 8 row 60=true := by decide +kernel

private theorem slice_61 : slice 509 8 row 61=true := by decide +kernel

private theorem slice_62 : slice 509 8 row 62=true := by decide +kernel

private theorem slice_63 : slice 509 8 row 63=true := by decide +kernel


private theorem allRows : (List.range 509).all row=true := by
  apply of_slices (width:=8) (by decide)
  intro i inside
  change i<64 at inside
  have options : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨ i=28 ∨ i=29 ∨ i=30 ∨ i=31 ∨ i=32 ∨ i=33 ∨ i=34 ∨ i=35 ∨ i=36 ∨ i=37 ∨ i=38 ∨ i=39 ∨ i=40 ∨ i=41 ∨ i=42 ∨ i=43 ∨ i=44 ∨ i=45 ∨ i=46 ∨ i=47 ∨ i=48 ∨ i=49 ∨ i=50 ∨ i=51 ∨ i=52 ∨ i=53 ∨ i=54 ∨ i=55 ∨ i=56 ∨ i=57 ∨ i=58 ∨ i=59 ∨ i=60 ∨ i=61 ∨ i=62 ∨ i=63 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact slice_0
  · exact slice_1
  · exact slice_2
  · exact slice_3
  · exact slice_4
  · exact slice_5
  · exact slice_6
  · exact slice_7
  · exact slice_8
  · exact slice_9
  · exact slice_10
  · exact slice_11
  · exact slice_12
  · exact slice_13
  · exact slice_14
  · exact slice_15
  · exact slice_16
  · exact slice_17
  · exact slice_18
  · exact slice_19
  · exact slice_20
  · exact slice_21
  · exact slice_22
  · exact slice_23
  · exact slice_24
  · exact slice_25
  · exact slice_26
  · exact slice_27
  · exact slice_28
  · exact slice_29
  · exact slice_30
  · exact slice_31
  · exact slice_32
  · exact slice_33
  · exact slice_34
  · exact slice_35
  · exact slice_36
  · exact slice_37
  · exact slice_38
  · exact slice_39
  · exact slice_40
  · exact slice_41
  · exact slice_42
  · exact slice_43
  · exact slice_44
  · exact slice_45
  · exact slice_46
  · exact slice_47
  · exact slice_48
  · exact slice_49
  · exact slice_50
  · exact slice_51
  · exact slice_52
  · exact slice_53
  · exact slice_54
  · exact slice_55
  · exact slice_56
  · exact slice_57
  · exact slice_58
  · exact slice_59
  · exact slice_60
  · exact slice_61
  · exact slice_62
  · exact slice_63

private theorem twoRows : (List.range 509).all twoRow=true := by
  apply List.all_eq_true.mpr
  intro i hi
  exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp allRows i hi)).1

private theorem threeRows : (List.range 509).all threeRow=true := by
  apply List.all_eq_true.mpr
  intro i hi
  exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp allRows i hi)).2

theorem checked : from123 127=true := by
  have first : Odd123TwoCutCheck.verify 127=true := twoRows
  have second : Odd123TripleCheck.verify 127=true := threeRows
  exact Bool.and_eq_true_iff.mpr ⟨first,second⟩

#print axioms checked

end Erdos556External.OddFinite225Rows127
