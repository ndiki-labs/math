module
import all C8Hamilton24Stage1
import all C8Hamilton24Stage2

/-! Christian Hissibini, private. The Hamiltonian case for order 24. -/
namespace Erdos556External.C8HamiltonPrune
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

theorem cap24 (G : Graph 24) (rim : ∀ i,G.Adj i (cycleStep i 1))
    (avoid : ¬ContainsExact G 8) : G.edgeCount≤97 := by
  by_contra excess
  have large : 97<G.edgeCount := by omega
  have start : initial 24=[2,3,4,5,6,8,9,10,11,12] := by decide +kernel
  have h0 := initial_allowed G (by decide) rim avoid
  rw [start] at h0
  have h1 := prune G (by decide) rim avoid large h0 stage24At1
  have h2 := prune G (by decide) rim avoid large h1 stage24At2
  exact excess (count_only G (by decide) rim avoid [] h2 (by decide +kernel))

#print axioms cap24
end Erdos556External.C8HamiltonPrune
