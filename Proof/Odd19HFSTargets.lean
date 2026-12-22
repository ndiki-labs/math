module

import all Odd19HFSEvenBoundary
import all NearQuarterRelation

/-! Private Erdős #556 collaboration under Christian Hissibini.
The same Hamiltonian interpolation holds for all odd target lengths from 19 on. -/
namespace Erdos556External.Odd19HFSTargets

set_option autoImplicit false

theorem hamiltonian (target : Nat) (large : 19≤target) (odd : target%2=1) :
    NearQuarterCycleDescent.HamiltonianInput target := by
  let k := (target-5)/2
  have exactLength : target=2*k+5 := by dsimp [k];omega
  rw [exactLength]
  apply OddHFSInduction.exact (by omega)
  intro G nonbip dense rim
  let : NeZero (2*k+4) := ⟨by omega⟩
  exact Odd19HFSEvenBoundary.even (m:=2*k+4) G (by omega) (by omega) nonbip dense rim

theorem cycle {n target : Nat} (large : 19≤target) (parity : target%2=1)
    (G : RamseyC9.Graph n) (nonbip : ¬G.Bipartite)
    (density : (n-1)*(n-1)+4<4*G.edgeCount)
    (long : G.HasCycleAtLeast target) : G.HasCycleLength target :=
  NearQuarterRelation.cycle (by omega) (hamiltonian target large parity) G nonbip density long

#print axioms hamiltonian
#print axioms cycle
end Erdos556External.Odd19HFSTargets
