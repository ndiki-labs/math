module
import all C8HamiltonPrune

/-! Christian Hissibini, private. Hamiltonian rim 16, chord elimination stage 3. -/
namespace Erdos556External.C8HamiltonPrune
open RamseyC9 ExteriorBlockReduction C8RimCover C8ThreeChordRims
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def plan3 : Plan 16 := ⟨[],[
  ([(1,14),(12,15)],[((1,14),(12,15),word 0 15 12 13 14 1 2 3)]),
  ([(4,7),(2,5)],[((4,7),(2,5),word 0 1 2 5 6 7 4 3)]),
  ([(4,6)],[]),
  ([(3,5)],[]),
  ([(0,2)],[]),
  ([(1,3)],[]),
  ([(13,15)],[]),
  ([(0,13)],[]),
  ([(8,10)],[]),
  ([(0,14)],[]),
  ([(5,8)],[]),
  ([(11,14)],[]),
  ([(1,15)],[]),
  ([(6,8)],[]),
  ([(7,9)],[]),
  ([(12,14)],[]),
  ([(9,12)],[]),
  ([(8,11)],[]),
  ([(9,11)],[]),
  ([(6,9)],[]),
  ([(7,10)],[]),
  ([(2,4)],[]),
  ([(5,7)],[]),
  ([(11,13)],[]),
  ([(2,15)],[]),
  ([(1,4)],[]),
  ([(10,12)],[]),
  ([(3,6)],[]),
  ([(10,13)],[]),
]⟩
private theorem check3 : C8ThreeChordRims.check [2,3] (0,3) plan3 47 := by
  apply C8ThreeChordRims.check_of_reflection <;> decide +kernel

theorem lateStage16At3 : Stage 16 47 [2,3] [2] := by
  intro d old discarded
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at old discarded
  have cases : d=3 := by omega
  rcases cases with rfl
  · exact ⟨(0,3),plan3,rfl,rfl,check3⟩

#print axioms lateStage16At3
end Erdos556External.C8HamiltonPrune
