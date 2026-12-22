module
import all Even21SixFanSearch7

namespace Erdos556External.Even21SixFan7
open FiniteBooleanRows
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000

theorem check0n8 (pair : Fin 3) : verify 0 8 pair=true := by
  apply of_slices (width:=6) (by decide)
  intro j hj
  change j<1 at hj
  have cuts : j=0 := by omega
  have pairs : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  rcases cuts with rfl <;> rcases pairs with rfl|rfl|rfl <;> decide +kernel

end Erdos556External.Even21SixFan7
