module
import all C8LateHamilton20Stage1
import all C8LateHamilton20Stage2
import all C8LateHamilton20Stage3

/-! Christian Hissibini, private. The Hamiltonian case for order 20. -/
namespace Erdos556External.C8HamiltonPrune
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

theorem lateCap20 (G : Graph 20) (rim : ∀ i,G.Adj i (cycleStep i 1))
    (avoid : ¬ContainsExact G 8) : G.edgeCount≤66 := by
  by_contra excess
  have large : 66<G.edgeCount := by omega
  have start : initial 20=[2,3,4,5,6,8,9,10] := by decide +kernel
  have h0 := initial_allowed G (by decide) rim avoid
  rw [start] at h0
  have h1 := prune G (by decide) rim avoid large h0 lateStage20At1
  have h2 := prune G (by decide) rim avoid large h1 lateStage20At2
  have h3 := prune G (by decide) rim avoid large h2 lateStage20At3
  exact excess (count_only G (by decide) rim avoid [2,3] h3 (by decide +kernel))

#print axioms lateCap20
end Erdos556External.C8HamiltonPrune
