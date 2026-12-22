module
import all Odd65HeadTriple
import all Odd65HeadTwoNumbers
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini, private. Exact head separator certificates. -/
namespace Erdos556External.Odd65Cert66Pairs

open FiniteBooleanRows
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem pairs : Odd65HeadTwoNumbers.verify 66=true := by
  apply of_slices (width:=1) (by decide)
  intro j hj
  change j<5 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms pairs
end Erdos556External.Odd65Cert66Pairs
