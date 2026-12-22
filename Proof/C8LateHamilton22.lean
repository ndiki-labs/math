module
import all C8LateHamilton22Stage1
import all C8LateHamilton22Stage2
import all C8LateHamilton22Stage3
import all C8LateHamilton22Stage4
import all C8LateHamilton22Stage5
import all C8LateHamilton22Stage6

/-! Christian Hissibini, private. The Hamiltonian case for order 22. -/
namespace Erdos556External.C8HamiltonPrune
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

theorem lateCap22 (G : Graph 22) (rim : ∀ i,G.Adj i (cycleStep i 1))
    (avoid : ¬ContainsExact G 8) : G.edgeCount≤74 := by
  by_contra excess
  have large : 74<G.edgeCount := by omega
  have start : initial 22=[2,3,4,5,6,8,9,10,11] := by decide +kernel
  have h0 := initial_allowed G (by decide) rim avoid
  rw [start] at h0
  have h1 := prune G (by decide) rim avoid large h0 lateStage22At1
  have h2 := prune G (by decide) rim avoid large h1 lateStage22At2
  have h3 := prune G (by decide) rim avoid large h2 lateStage22At3
  have h4 := prune G (by decide) rim avoid large h3 lateStage22At4
  have h5 := prune G (by decide) rim avoid large h4 lateStage22At5
  have h6 := prune G (by decide) rim avoid large h5 lateStage22At6
  exact excess (count_only G (by decide) rim avoid [2,4] h6 (by decide +kernel))

#print axioms lateCap22
end Erdos556External.C8HamiltonPrune
