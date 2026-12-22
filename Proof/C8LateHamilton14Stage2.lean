module
import all C8HamiltonPrune

/-! Christian Hissibini, private. Hamiltonian rim 14, chord elimination stage 2. -/
namespace Erdos556External.C8HamiltonPrune
open RamseyC9 ExteriorBlockReduction C8RimCover C8ThreeChordRims
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def plan3 : Plan 14 := ⟨[],[
  ([(1,13)],[]),
  ([(2,13)],[]),
  ([(10,12)],[]),
  ([(2,4)],[]),
  ([(3,5)],[]),
  ([(0,12)],[]),
  ([(9,11)],[]),
  ([(11,13)],[]),
  ([(1,4)],[]),
  ([(0,2)],[]),
  ([(1,3)],[]),
  ([(4,6)],[]),
  ([(6,8)],[]),
  ([(7,9)],[]),
  ([(8,10)],[]),
  ([(5,7)],[]),
  ([(2,5),(1,12)],[((2,5),(1,12),word 0 13 12 1 2 5 4 3)]),
  ([(9,12),(6,9),(3,6)],[((9,12),(6,9),word 0 13 12 9 6 5 4 3),((9,12),(3,6),word 0 13 12 9 8 7 6 3),((6,9),(3,6),word 0 13 12 11 10 9 6 3)]),
  ([(5,8),(8,11),(0,11)],[((5,8),(8,11),word 0 13 12 11 8 5 4 3),((5,8),(0,11),word 0 11 10 9 8 5 4 3),((8,11),(0,11),word 0 11 8 7 6 5 4 3)]),
  ([(4,7),(10,13),(7,10)],[((4,7),(10,13),word 0 13 10 9 8 7 4 3),((4,7),(7,10),word 0 13 12 11 10 7 4 3),((10,13),(7,10),word 0 13 10 7 6 5 4 3)]),
]⟩
private theorem check3 : C8ThreeChordRims.check [2,3] (0,3) plan3 38 := by
  apply C8ThreeChordRims.check_of_reflection <;> decide +kernel

theorem lateStage14At2 : Stage 14 38 [2,3] [2] := by
  intro d old discarded
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at old discarded
  have cases : d=3 := by omega
  rcases cases with rfl
  · exact ⟨(0,3),plan3,rfl,rfl,check3⟩

#print axioms lateStage14At2
end Erdos556External.C8HamiltonPrune
