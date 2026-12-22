module
import all C8LateHamilton18Stage1

/-! Christian Hissibini, private. The Hamiltonian case for order 18. -/
namespace Erdos556External.C8HamiltonPrune
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

theorem lateCap18 (G : Graph 18) (rim : ∀ i,G.Adj i (cycleStep i 1))
    (avoid : ¬ContainsExact G 8) : G.edgeCount≤61 := by
  by_contra excess
  have large : 61<G.edgeCount := by omega
  have start : initial 18=[2,3,4,5,6,8,9] := by decide +kernel
  have h0 := initial_allowed G (by decide) rim avoid
  rw [start] at h0
  have h1 := prune G (by decide) rim avoid large h0 lateStage18At1
  exact excess (count_only G (by decide) rim avoid [2,3] h1 (by decide +kernel))

#print axioms lateCap18
end Erdos556External.C8HamiltonPrune
