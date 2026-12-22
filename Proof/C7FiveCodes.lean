module
import all C7TriangleGap
namespace Erdos556External.C7FiveCodes
open Erdos556
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000

abbrev Near (i j : Fin 5) := next i=j ∨ next j=i
abbrev Far (i j : Fin 5) := i≠j ∧ ¬Near i j

theorem long : ∀ i j : Fin 5, Near i j →
    ∃ a b c : Fin 5,[i,a,b,c,j].Nodup ∧ Near i a ∧ Near a b ∧ Near b c ∧ Near c j := by
  decide +kernel

theorem short : ∀ i j : Fin 5, Far i j →
    ∃ a b : Fin 5,[i,a,b,j].Nodup ∧ Near i a ∧ Near a b ∧ Near b j := by
  decide +kernel

theorem cover : ∀ i j k : Fin 5,Far i j→i=k ∨ j=k ∨ Near i k ∨ Near j k := by
  decide +kernel

theorem bridge : ∀ i j k l : Fin 5,Far i j→Far k l→
    Far i k ∨ Far i l ∨ Far j k ∨ Far j l := by
  decide +kernel
#print axioms bridge
end Erdos556External.C7FiveCodes
