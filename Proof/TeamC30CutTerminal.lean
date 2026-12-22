module
import all TeamC30CutTables

namespace Erdos556External.TeamC30CutTerminal
open TeamC30CutTables
open Even47Numerics (order pairs)
set_option autoImplicit false

theorem strict : 3*values (order 15)<pairs (order 15) := by decide +kernel

theorem exactCap : values 117=2259 := by decide +kernel

#print axioms strict
#print axioms exactCap
end Erdos556External.TeamC30CutTerminal
