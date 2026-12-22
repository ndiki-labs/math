module
import all Erdos556External.Odd112SeparatorExecutable
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini, private. The original two-side Boolean
predicate for C223 is recovered through the fidelity bridge. -/
namespace Erdos556External.Odd223TwoCutNumbers

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def row (i : Nat) : Bool :=
  (List.range 30).all (Odd112SeparatorExecutable.two 111 (445+i))

private theorem block_0 : FiniteBooleanRows.slice 445 32 row 0=true := by decide +kernel

private theorem block_1 : FiniteBooleanRows.slice 445 32 row 1=true := by decide +kernel

private theorem block_2 : FiniteBooleanRows.slice 445 32 row 2=true := by decide +kernel

private theorem block_3 : FiniteBooleanRows.slice 445 32 row 3=true := by decide +kernel

private theorem block_4 : FiniteBooleanRows.slice 445 32 row 4=true := by decide +kernel

private theorem block_5 : FiniteBooleanRows.slice 445 32 row 5=true := by decide +kernel

private theorem block_6 : FiniteBooleanRows.slice 445 32 row 6=true := by decide +kernel

private theorem block_7 : FiniteBooleanRows.slice 445 32 row 7=true := by decide +kernel

private theorem block_8 : FiniteBooleanRows.slice 445 32 row 8=true := by decide +kernel

private theorem block_9 : FiniteBooleanRows.slice 445 32 row 9=true := by decide +kernel

private theorem block_10 : FiniteBooleanRows.slice 445 32 row 10=true := by decide +kernel

private theorem block_11 : FiniteBooleanRows.slice 445 32 row 11=true := by decide +kernel

private theorem block_12 : FiniteBooleanRows.slice 445 32 row 12=true := by decide +kernel

private theorem block_13 : FiniteBooleanRows.slice 445 32 row 13=true := by decide +kernel

theorem checked : Odd112SeparatorExecutable.checkTwo 111=true := by
  change (List.range 445).all row=true
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<14 at within
  have alternatives : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

#print axioms checked

end Erdos556External.Odd223TwoCutNumbers
