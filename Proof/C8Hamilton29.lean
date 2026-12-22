module
import all C8Hamilton29Stage1
import all C8Hamilton29Stage2
import all C8Hamilton29Stage3

/-! Christian Hissibini, private. The Hamiltonian case for order 29. -/
namespace Erdos556External.C8HamiltonPrune
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

theorem cap29 (G : Graph 29) (rim : ∀ i,G.Adj i (cycleStep i 1))
    (avoid : ¬ContainsExact G 8) : G.edgeCount≤135 := by
  by_contra excess
  have large : 135<G.edgeCount := by omega
  have start : initial 29=[2,3,4,5,6,8,9,10,11,12,13,14] := by decide +kernel
  have h0 := initial_allowed G (by decide) rim avoid
  rw [start] at h0
  have h1 := prune G (by decide) rim avoid large h0 stage29At1
  have h2 := prune G (by decide) rim avoid large h1 stage29At2
  have h3 := prune G (by decide) rim avoid large h2 stage29At3
  exact excess (count_only G (by decide) rim avoid [] h3 (by decide +kernel))

#print axioms cap29
end Erdos556External.C8HamiltonPrune
