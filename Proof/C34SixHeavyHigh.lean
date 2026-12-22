module
import all C34SixHeavySearch

namespace Erdos556External.C34SixHeavySearch
open FiniteBooleanRows
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

theorem check0n7 (pair : Fin 3) : verify 0 7 pair=true := by
  apply of_slices (width:=6) (by decide)
  intro j hj
  change j<2 at hj
  have pairs : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  have cuts : j=0 ∨ j=1 := by omega
  rcases cuts with rfl|rfl <;> rcases pairs with rfl|rfl|rfl <;> decide +kernel

theorem check0n8 (pair : Fin 3) : verify 0 8 pair=true := by
  apply of_slices (width:=6) (by decide)
  intro j hj
  change j<1 at hj
  have pairs : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  have cuts : j=0 := by omega
  subst j
  rcases pairs with rfl|rfl|rfl <;> decide +kernel

theorem check1n7 (pair : Fin 3) : verify 1 7 pair=true := by
  apply of_slices (width:=6) (by decide)
  intro j hj
  change j<2 at hj
  have pairs : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  have cuts : j=0 ∨ j=1 := by omega
  rcases cuts with rfl|rfl <;> rcases pairs with rfl|rfl|rfl <;> decide +kernel

theorem check1n8 (pair : Fin 3) : verify 1 8 pair=true := by
  apply of_slices (width:=6) (by decide)
  intro j hj
  change j<1 at hj
  have pairs : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  have cuts : j=0 := by omega
  subst j
  rcases pairs with rfl|rfl|rfl <;> decide +kernel
end Erdos556External.C34SixHeavySearch
