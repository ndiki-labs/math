module
import all Odd28TailRows22
import all Odd28TailRows23
import all Odd28TailRows24
import all Odd28TailRows25
import all Odd28TailRows26
import all Odd28TailRows27
namespace Erdos556External.Odd28Numbers
open FiniteBooleanRows
set_option maxRecDepth 32768
set_option maxHeartbeats 7000000

theorem tail : Odd28LateRows.verifyTail 28=true := by
  change (List.range 110).all Odd28TailRows.tailCell=true
  apply of_slices (width:=4) (by decide)
  intro j hj
  change j<28 at hj
  by_cases early : j<22
  · exact Odd28TailRows.early j early
  have late : j=22 ∨ j=23 ∨ j=24 ∨ j=25 ∨ j=26 ∨ j=27 := by omega
  rcases late with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Odd28TailRows.row22
  · exact Odd28TailRows.row23
  · exact Odd28TailRows.row24
  · exact Odd28TailRows.row25
  · exact Odd28TailRows.row26
  · exact Odd28TailRows.row27

end Erdos556External.Odd28Numbers
