module
import all C8LateHamilton26Stage1
import all C8LateHamilton26Stage2
import all C8LateHamilton26Stage3
import all C8LateHamilton26Stage4
import all C8LateHamilton26Stage5
import all C8LateHamilton26Stage6

/-! Christian Hissibini, private. The Hamiltonian case for order 26. -/
namespace Erdos556External.C8HamiltonPrune
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

theorem lateCap26 (G : Graph 26) (rim : ∀ i,G.Adj i (cycleStep i 1))
    (avoid : ¬ContainsExact G 8) : G.edgeCount≤107 := by
  by_contra excess
  have large : 107<G.edgeCount := by omega
  have start : initial 26=[2,3,4,5,6,8,9,10,11,12,13] := by decide +kernel
  have h0 := initial_allowed G (by decide) rim avoid
  rw [start] at h0
  have h1 := prune G (by decide) rim avoid large h0 lateStage26At1
  have h2 := prune G (by decide) rim avoid large h1 lateStage26At2
  have h3 := prune G (by decide) rim avoid large h2 lateStage26At3
  have h4 := prune G (by decide) rim avoid large h3 lateStage26At4
  have h5 := prune G (by decide) rim avoid large h4 lateStage26At5
  have h6 := prune G (by decide) rim avoid large h5 lateStage26At6
  exact excess (count_only G (by decide) rim avoid [] h6 (by decide +kernel))

#print axioms lateCap26
end Erdos556External.C8HamiltonPrune
