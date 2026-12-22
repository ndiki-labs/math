module
import all C8Hamilton27Stage1
import all C8Hamilton27Stage2
import all C8Hamilton27Stage3

/-! Christian Hissibini, private. The Hamiltonian case for order 27. -/
namespace Erdos556External.C8HamiltonPrune
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

theorem cap27 (G : Graph 27) (rim : ∀ i,G.Adj i (cycleStep i 1))
    (avoid : ¬ContainsExact G 8) : G.edgeCount≤119 := by
  by_contra excess
  have large : 119<G.edgeCount := by omega
  have start : initial 27=[2,3,4,5,6,8,9,10,11,12,13] := by decide +kernel
  have h0 := initial_allowed G (by decide) rim avoid
  rw [start] at h0
  have h1 := prune G (by decide) rim avoid large h0 stage27At1
  have h2 := prune G (by decide) rim avoid large h1 stage27At2
  have h3 := prune G (by decide) rim avoid large h2 stage27At3
  exact excess (count_only G (by decide) rim avoid [2] h3 (by decide +kernel))

#print axioms cap27
end Erdos556External.C8HamiltonPrune
