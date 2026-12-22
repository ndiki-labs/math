module
import all Odd28HeadRows
namespace Erdos556External.Odd28Numbers
open FiniteBooleanRows
set_option maxRecDepth 32768
set_option maxHeartbeats 7000000

theorem head : Odd28HeadRows.verify 28=true := by
  apply of_slices (width:=10) (by decide)
  intro j hj
  change j<9 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel


end Erdos556External.Odd28Numbers
