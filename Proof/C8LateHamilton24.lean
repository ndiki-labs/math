module
import all C8LateHamilton24Stage1
import all C8LateHamilton24Stage2
import all C8LateHamilton24Stage3
import all C8LateHamilton24Stage4

/-! Christian Hissibini, private. The Hamiltonian case for order 24. -/
namespace Erdos556External.C8HamiltonPrune
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

theorem lateCap24 (G : Graph 24) (rim : ∀ i,G.Adj i (cycleStep i 1))
    (avoid : ¬ContainsExact G 8) : G.edgeCount≤92 := by
  by_contra excess
  have large : 92<G.edgeCount := by omega
  have start : initial 24=[2,3,4,5,6,8,9,10,11,12] := by decide +kernel
  have h0 := initial_allowed G (by decide) rim avoid
  rw [start] at h0
  have h1 := prune G (by decide) rim avoid large h0 lateStage24At1
  have h2 := prune G (by decide) rim avoid large h1 lateStage24At2
  have h3 := prune G (by decide) rim avoid large h2 lateStage24At3
  have h4 := prune G (by decide) rim avoid large h3 lateStage24At4
  exact excess (count_only G (by decide) rim avoid [2,11,12] h4 (by decide +kernel))

#print axioms lateCap24
end Erdos556External.C8HamiltonPrune
