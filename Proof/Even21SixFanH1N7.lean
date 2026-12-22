module
import all Even21SixFanSearch7

namespace Erdos556External.Even21SixFan7
open FiniteBooleanRows
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000

theorem check1n7 (pair : Fin 3) : verify 1 7 pair=true := by
  apply of_slices (width:=6) (by decide)
  intro j hj
  change j<2 at hj
  have cuts : j=0 ∨ j=1 := by omega
  have pairs : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  rcases cuts with rfl|rfl <;> rcases pairs with rfl|rfl|rfl <;> decide +kernel

end Erdos556External.Even21SixFan7
