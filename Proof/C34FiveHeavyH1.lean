module
import all C34FiveHeavySearch

namespace Erdos556External.C34FiveHeavySearch
open FiniteBooleanRows
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

theorem check1n0 (pair : Fin 3) : verify 1 0 pair=true := by
  apply of_slices (width:=6) (by decide)
  intro j hj
  change j<1 at hj
  have pairs : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  have cuts : j=0 := by omega
  rcases cuts with rfl <;> rcases pairs with rfl|rfl|rfl <;> decide +kernel

theorem check1n1 (pair : Fin 3) : verify 1 1 pair=true := by
  apply of_slices (width:=6) (by decide)
  intro j hj
  change j<1 at hj
  have pairs : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  have cuts : j=0 := by omega
  rcases cuts with rfl <;> rcases pairs with rfl|rfl|rfl <;> decide +kernel

theorem check1n2 (pair : Fin 3) : verify 1 2 pair=true := by
  apply of_slices (width:=6) (by decide)
  intro j hj
  change j<3 at hj
  have pairs : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  have cuts : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases cuts with rfl|rfl|rfl <;> rcases pairs with rfl|rfl|rfl <;> decide +kernel

theorem check1n3 (pair : Fin 3) : verify 1 3 pair=true := by
  apply of_slices (width:=6) (by decide)
  intro j hj
  change j<4 at hj
  have pairs : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  have cuts : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cuts with rfl|rfl|rfl|rfl <;> rcases pairs with rfl|rfl|rfl <;> decide +kernel

theorem check1n4 (pair : Fin 3) : verify 1 4 pair=true := by
  apply of_slices (width:=6) (by decide)
  intro j hj
  change j<3 at hj
  have pairs : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  have cuts : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases cuts with rfl|rfl|rfl <;> rcases pairs with rfl|rfl|rfl <;> decide +kernel

theorem check1n5 (pair : Fin 3) : verify 1 5 pair=true := by
  apply of_slices (width:=6) (by decide)
  intro j hj
  change j<1 at hj
  have pairs : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  have cuts : j=0 := by omega
  rcases cuts with rfl <;> rcases pairs with rfl|rfl|rfl <;> decide +kernel

theorem check1n6 (pair : Fin 3) : verify 1 6 pair=true := by
  apply of_slices (width:=6) (by decide)
  intro j hj
  change j<1 at hj
  have pairs : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  have cuts : j=0 := by omega
  rcases cuts with rfl <;> rcases pairs with rfl|rfl|rfl <;> decide +kernel

end Erdos556External.C34FiveHeavySearch
