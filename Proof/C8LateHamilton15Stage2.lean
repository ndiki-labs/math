module
import all C8HamiltonPrune

/-! Christian Hissibini, private. Hamiltonian rim 15, chord elimination stage 2. -/
namespace Erdos556External.C8HamiltonPrune
open RamseyC9 ExteriorBlockReduction C8RimCover C8ThreeChordRims
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def plan3 : Plan 15 := ⟨[],[
  ([(1,13),(11,14)],[((1,13),(11,14),word 0 14 11 12 13 1 2 3)]),
  ([(4,7),(2,5)],[((4,7),(2,5),word 0 1 2 5 6 7 4 3)]),
  ([(6,9)],[]),
  ([(7,9)],[]),
  ([(0,13)],[]),
  ([(6,8)],[]),
  ([(10,13)],[]),
  ([(8,10)],[]),
  ([(10,12)],[]),
  ([(4,6)],[]),
  ([(0,2)],[]),
  ([(1,3)],[]),
  ([(8,11)],[]),
  ([(9,11)],[]),
  ([(12,14)],[]),
  ([(2,14)],[]),
  ([(9,12)],[]),
  ([(0,12)],[]),
  ([(2,4)],[]),
  ([(1,14)],[]),
  ([(5,7)],[]),
  ([(11,13)],[]),
  ([(3,5)],[]),
  ([(1,4)],[]),
  ([(3,6)],[]),
  ([(7,10)],[]),
  ([(5,8)],[]),
]⟩
private theorem check3 : C8ThreeChordRims.check [2,3] (0,3) plan3 43 := by
  apply C8ThreeChordRims.check_of_reflection <;> decide +kernel

theorem lateStage15At2 : Stage 15 43 [2,3] [2] := by
  intro d old discarded
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at old discarded
  have cases : d=3 := by omega
  rcases cases with rfl
  · exact ⟨(0,3),plan3,rfl,rfl,check3⟩

#print axioms lateStage15At2
end Erdos556External.C8HamiltonPrune
