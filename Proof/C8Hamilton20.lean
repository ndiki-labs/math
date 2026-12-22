module
import all C8Hamilton20Stage1
import all C8Hamilton20Stage2

/-! Christian Hissibini, private. The Hamiltonian case for order 20. -/
namespace Erdos556External.C8HamiltonPrune
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

theorem cap20 (G : Graph 20) (rim : ∀ i,G.Adj i (cycleStep i 1))
    (avoid : ¬ContainsExact G 8) : G.edgeCount≤69 := by
  by_contra excess
  have large : 69<G.edgeCount := by omega
  have start : initial 20=[2,3,4,5,6,8,9,10] := by decide +kernel
  have h0 := initial_allowed G (by decide) rim avoid
  rw [start] at h0
  have h1 := prune G (by decide) rim avoid large h0 stage20At1
  have h2 := prune G (by decide) rim avoid large h1 stage20At2
  exact excess (count_only G (by decide) rim avoid [2] h2 (by decide +kernel))

#print axioms cap20
end Erdos556External.C8HamiltonPrune
