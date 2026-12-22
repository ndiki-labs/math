module
import all C8Hamilton19Stage1
import all C8Hamilton19Stage2
import all C8Hamilton19Stage3

/-! Christian Hissibini, private. The Hamiltonian case for order 19. -/
namespace Erdos556External.C8HamiltonPrune
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

theorem cap19 (G : Graph 19) (rim : ∀ i,G.Adj i (cycleStep i 1))
    (avoid : ¬ContainsExact G 8) : G.edgeCount≤62 := by
  by_contra excess
  have large : 62<G.edgeCount := by omega
  have start : initial 19=[2,3,4,5,6,8,9] := by decide +kernel
  have h0 := initial_allowed G (by decide) rim avoid
  rw [start] at h0
  have h1 := prune G (by decide) rim avoid large h0 stage19At1
  have h2 := prune G (by decide) rim avoid large h1 stage19At2
  have h3 := prune G (by decide) rim avoid large h2 stage19At3
  exact excess (count_only G (by decide) rim avoid [2,3] h3 (by decide +kernel))

#print axioms cap19
end Erdos556External.C8HamiltonPrune
