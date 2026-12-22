module
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic

/-! Christian Hissibini, private. Positions of two universal vertices on
a real twelve-rim. Non-antipodal positions leave six consecutive others. -/
namespace Erdos556External.C13RimPositions

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem six_away :
    ∀ a b : Fin 12, a≠b → b≠a+6 →
      ∃ i : Fin 12,∀ j : Fin 6, i+j.castAdd 6≠a ∧ i+j.castAdd 6≠b := by
  decide +kernel

theorem opposite_blocks :
    ∀ i : Fin 12,∀ j : Fin 5, i+(j.castAdd 7+1)≠i ∧ i+(j.castAdd 7+1)≠i+6 := by
  decide +kernel

theorem blocks_disjoint :
    ∀ i : Fin 12,∀ j k : Fin 5, i+(j.castAdd 7+1)≠(i+6)+(k.castAdd 7+1) := by
  decide +kernel

#print axioms six_away
#print axioms opposite_blocks
#print axioms blocks_disjoint
end Erdos556External.C13RimPositions
