module
import all C8LateHamilton25Stage1
import all C8LateHamilton25Stage2
import all C8LateHamilton25Stage3
import all C8LateHamilton25Stage4

/-! Christian Hissibini, private. The Hamiltonian case for order 25. -/
namespace Erdos556External.C8HamiltonPrune
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

theorem lateCap25 (G : Graph 25) (rim : ∀ i,G.Adj i (cycleStep i 1))
    (avoid : ¬ContainsExact G 8) : G.edgeCount≤101 := by
  by_contra excess
  have large : 101<G.edgeCount := by omega
  have start : initial 25=[2,3,4,5,6,8,9,10,11,12] := by decide +kernel
  have h0 := initial_allowed G (by decide) rim avoid
  rw [start] at h0
  have h1 := prune G (by decide) rim avoid large h0 lateStage25At1
  have h2 := prune G (by decide) rim avoid large h1 lateStage25At2
  have h3 := prune G (by decide) rim avoid large h2 lateStage25At3
  have h4 := prune G (by decide) rim avoid large h3 lateStage25At4
  exact excess (count_only G (by decide) rim avoid [] h4 (by decide +kernel))

#print axioms lateCap25
end Erdos556External.C8HamiltonPrune
