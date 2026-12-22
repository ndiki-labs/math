module
import all C8LateHamilton16Stage1
import all C8LateHamilton16Stage2
import all C8LateHamilton16Stage3

/-! Christian Hissibini, private. The Hamiltonian case for order 16. -/
namespace Erdos556External.C8HamiltonPrune
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

theorem lateCap16 (G : Graph 16) (rim : ∀ i,G.Adj i (cycleStep i 1))
    (avoid : ¬ContainsExact G 8) : G.edgeCount≤47 := by
  by_contra excess
  have large : 47<G.edgeCount := by omega
  have start : initial 16=[2,3,4,5,6,8] := by decide +kernel
  have h0 := initial_allowed G (by decide) rim avoid
  rw [start] at h0
  have h1 := prune G (by decide) rim avoid large h0 lateStage16At1
  have h2 := prune G (by decide) rim avoid large h1 lateStage16At2
  have h3 := prune G (by decide) rim avoid large h2 lateStage16At3
  exact excess (count_only G (by decide) rim avoid [2] h3 (by decide +kernel))

#print axioms lateCap16
end Erdos556External.C8HamiltonPrune
