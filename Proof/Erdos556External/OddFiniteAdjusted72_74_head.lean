module
public meta import Lean.PrivateName
import all Erdos556External.OddAdjustedRamp72HeadTriple
import all Erdos556External.OddAdjustedRamp72HeadTwoNumbers
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini, private. A necessary premise of the actual
colouring proof for the shorter odd ramp. -/
namespace Erdos556External.OddFiniteAdjusted72_74_head

open FiniteBooleanRows 
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "headTripleRow%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddAdjustedRamp72HeadTriple name.getId))

private def row (i : Nat) : Bool :=
  (headTripleRow% Erdos556External.OddAdjustedRamp72HeadTriple.row) 74 (297+i/31) (i%31)

private theorem certified_0 : slice 93 8 row 0=true := by decide +kernel
private theorem certified_1 : slice 93 8 row 1=true := by decide +kernel
private theorem certified_2 : slice 93 8 row 2=true := by decide +kernel
private theorem certified_3 : slice 93 8 row 3=true := by decide +kernel
private theorem certified_4 : slice 93 8 row 4=true := by decide +kernel
private theorem certified_5 : slice 93 8 row 5=true := by decide +kernel
private theorem certified_6 : slice 93 8 row 6=true := by decide +kernel
private theorem certified_7 : slice 93 8 row 7=true := by decide +kernel
private theorem certified_8 : slice 93 8 row 8=true := by decide +kernel
private theorem certified_9 : slice 93 8 row 9=true := by decide +kernel
private theorem certified_10 : slice 93 8 row 10=true := by decide +kernel
private theorem certified_11 : slice 93 8 row 11=true := by decide +kernel

private theorem certified : (List.range 93).all row=true := by
  apply of_slices (width:=8) (by decide)
  intro j hj
  change j<12 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact certified_0
  · exact certified_1
  · exact certified_2
  · exact certified_3
  · exact certified_4
  · exact certified_5
  · exact certified_6
  · exact certified_7
  · exact certified_8
  · exact certified_9
  · exact certified_10
  · exact certified_11

theorem triples : OddAdjustedRamp72HeadTriple.verify 74=true := by
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro t ht
  have first := List.mem_range.mp hi
  have second := List.mem_range.mp ht
  have check := List.all_eq_true.mp certified (31*i+t) (List.mem_range.mpr (by omega))
  unfold row at check
  rw [show (31*i+t)/31=i by omega,show (31*i+t)%31=t by omega] at check
  exact check

theorem pairs : OddAdjustedRamp72HeadTwoNumbers.verify 74=true := by
  apply of_slices (width:=1) (by decide)
  intro j hj
  change j<3 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases cases with rfl|rfl|rfl <;> decide +kernel

#print axioms triples
#print axioms pairs

end Erdos556External.OddFiniteAdjusted72_74_head
