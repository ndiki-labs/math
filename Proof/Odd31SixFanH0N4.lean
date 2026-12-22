module
import all Odd31SixFanSearch10

namespace Erdos556External.Odd31SixFanCatalogue10
open FiniteBooleanRows
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000

theorem check0n4 (pair : Fin 3) : verify 0 4 pair=true := by
  apply of_slices (width:=12) (by decide)
  intro j hj
  change j<6 at hj
  have cuts : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  have pairs : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  rcases cuts with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases pairs with rfl|rfl|rfl <;> decide +kernel

end Erdos556External.Odd31SixFanCatalogue10
