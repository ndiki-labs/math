module
import all C8Hamilton28Stage1
import all C8Hamilton28Stage2
import all C8Hamilton28Stage3
import all C8Hamilton28Stage4
import all C8Hamilton28Stage5

/-! Christian Hissibini, private. The Hamiltonian case for order 28. -/
namespace Erdos556External.C8HamiltonPrune
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

theorem cap28 (G : Graph 28) (rim : ∀ i,G.Adj i (cycleStep i 1))
    (avoid : ¬ContainsExact G 8) : G.edgeCount≤123 := by
  by_contra excess
  have large : 123<G.edgeCount := by omega
  have start : initial 28=[2,3,4,5,6,8,9,10,11,12,13,14] := by decide +kernel
  have h0 := initial_allowed G (by decide) rim avoid
  rw [start] at h0
  have h1 := prune G (by decide) rim avoid large h0 stage28At1
  have h2 := prune G (by decide) rim avoid large h1 stage28At2
  have h3 := prune G (by decide) rim avoid large h2 stage28At3
  have h4 := prune G (by decide) rim avoid large h3 stage28At4
  have h5 := prune G (by decide) rim avoid large h4 stage28At5
  exact excess (count_only G (by decide) rim avoid [] h5 (by decide +kernel))

#print axioms cap28
end Erdos556External.C8HamiltonPrune
