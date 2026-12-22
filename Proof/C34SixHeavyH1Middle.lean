module
import all C34SixHeavySearch

namespace Erdos556External.C34SixHeavySearch
open FiniteBooleanRows
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

theorem check1n4 (pair : Fin 3) : verify 1 4 pair=true := by
  apply of_slices (width:=6) (by decide)
  intro j hj
  change j<12 at hj
  have pairs : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  have cuts : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 := by omega
  rcases cuts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases pairs with rfl|rfl|rfl <;> decide +kernel

theorem check1n5 (pair : Fin 3) : verify 1 5 pair=true := by
  apply of_slices (width:=6) (by decide)
  intro j hj
  change j<10 at hj
  have pairs : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  have cuts : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases cuts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases pairs with rfl|rfl|rfl <;> decide +kernel

theorem check1n6 (pair : Fin 3) : verify 1 6 pair=true := by
  apply of_slices (width:=6) (by decide)
  intro j hj
  change j<5 at hj
  have pairs : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  have cuts : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases cuts with rfl|rfl|rfl|rfl|rfl <;> rcases pairs with rfl|rfl|rfl <;> decide +kernel
end Erdos556External.C34SixHeavySearch
