module
import all C8LateHamilton15Stage1
import all C8LateHamilton15Stage2

/-! Christian Hissibini, private. The Hamiltonian case for order 15. -/
namespace Erdos556External.C8HamiltonPrune
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

theorem lateCap15 (G : Graph 15) (rim : ∀ i,G.Adj i (cycleStep i 1))
    (avoid : ¬ContainsExact G 8) : G.edgeCount≤43 := by
  by_contra excess
  have large : 43<G.edgeCount := by omega
  have start : initial 15=[2,3,4,5,6] := by decide +kernel
  have h0 := initial_allowed G (by decide) rim avoid
  rw [start] at h0
  have h1 := prune G (by decide) rim avoid large h0 lateStage15At1
  have h2 := prune G (by decide) rim avoid large h1 lateStage15At2
  exact excess (count_only G (by decide) rim avoid [2] h2 (by decide +kernel))

#print axioms lateCap15
end Erdos556External.C8HamiltonPrune
