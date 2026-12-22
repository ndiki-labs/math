module
import all Odd70HeadTwoNumbers
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini, private. Every two-component head separator
pays its edge budget or meets one of the verified path criteria. -/
namespace Erdos556External.Odd70Cert70Pairs

open FiniteBooleanRows
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem pairs : Odd70HeadTwoNumbers.verify 70=true := by
  apply of_slices (width:=1) (by decide)
  intro j hj
  change j<16 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms pairs
end Erdos556External.Odd70Cert70Pairs
