module
import all C34SixHeavySearch

namespace Erdos556External.C34SixHeavySearch
open FiniteBooleanRows
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

theorem check0n0 (pair : Fin 3) : verify 0 0 pair=true := by
  apply of_slices (width:=6) (by decide)
  intro j hj
  change j<1 at hj
  have pairs : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  have cuts : j=0 := by omega
  subst j
  rcases pairs with rfl|rfl|rfl <;> decide +kernel

theorem check0n1 (pair : Fin 3) : verify 0 1 pair=true := by
  apply of_slices (width:=6) (by decide)
  intro j hj
  change j<2 at hj
  have pairs : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  have cuts : j=0 ∨ j=1 := by omega
  rcases cuts with rfl|rfl <;> rcases pairs with rfl|rfl|rfl <;> decide +kernel

theorem check0n2 (pair : Fin 3) : verify 0 2 pair=true := by
  apply of_slices (width:=6) (by decide)
  intro j hj
  change j<5 at hj
  have pairs : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  have cuts : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases cuts with rfl|rfl|rfl|rfl|rfl <;> rcases pairs with rfl|rfl|rfl <;> decide +kernel

theorem check0n3 (pair : Fin 3) : verify 0 3 pair=true := by
  apply of_slices (width:=6) (by decide)
  intro j hj
  change j<10 at hj
  have pairs : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  have cuts : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases cuts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases pairs with rfl|rfl|rfl <;> decide +kernel

theorem check1n0 (pair : Fin 3) : verify 1 0 pair=true := by
  apply of_slices (width:=6) (by decide)
  intro j hj
  change j<1 at hj
  have pairs : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  have cuts : j=0 := by omega
  subst j
  rcases pairs with rfl|rfl|rfl <;> decide +kernel

theorem check1n1 (pair : Fin 3) : verify 1 1 pair=true := by
  apply of_slices (width:=6) (by decide)
  intro j hj
  change j<2 at hj
  have pairs : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  have cuts : j=0 ∨ j=1 := by omega
  rcases cuts with rfl|rfl <;> rcases pairs with rfl|rfl|rfl <;> decide +kernel

theorem check1n2 (pair : Fin 3) : verify 1 2 pair=true := by
  apply of_slices (width:=6) (by decide)
  intro j hj
  change j<5 at hj
  have pairs : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  have cuts : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases cuts with rfl|rfl|rfl|rfl|rfl <;> rcases pairs with rfl|rfl|rfl <;> decide +kernel

theorem check1n3 (pair : Fin 3) : verify 1 3 pair=true := by
  apply of_slices (width:=6) (by decide)
  intro j hj
  change j<10 at hj
  have pairs : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  have cuts : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases cuts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases pairs with rfl|rfl|rfl <;> decide +kernel
end Erdos556External.C34SixHeavySearch
