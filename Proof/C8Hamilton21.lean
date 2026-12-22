module
import all C8Hamilton21Stage1
import all C8Hamilton21Stage2

/-! Christian Hissibini, private. The Hamiltonian case for order 21. -/
namespace Erdos556External.C8HamiltonPrune
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

theorem cap21 (G : Graph 21) (rim : ∀ i,G.Adj i (cycleStep i 1))
    (avoid : ¬ContainsExact G 8) : G.edgeCount≤73 := by
  by_contra excess
  have large : 73<G.edgeCount := by omega
  have start : initial 21=[2,3,4,5,6,8,9,10] := by decide +kernel
  have h0 := initial_allowed G (by decide) rim avoid
  rw [start] at h0
  have h1 := prune G (by decide) rim avoid large h0 stage21At1
  have h2 := prune G (by decide) rim avoid large h1 stage21At2
  exact excess (count_only G (by decide) rim avoid [2] h2 (by decide +kernel))

#print axioms cap21
end Erdos556External.C8HamiltonPrune
