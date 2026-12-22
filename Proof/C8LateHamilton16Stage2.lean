module
import all C8HamiltonPrune

/-! Christian Hissibini, private. Hamiltonian rim 16, chord elimination stage 2. -/
namespace Erdos556External.C8HamiltonPrune
open RamseyC9 ExteriorBlockReduction C8RimCover C8ThreeChordRims
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def plan4 : Plan 16 := ⟨[((1,13),word 1 2 3 4 0 15 14 13),((3,7),word 0 1 2 3 7 6 5 4)],[
  ([(4,6)],[]),
  ([(11,13)],[]),
  ([(9,11)],[]),
  ([(7,9)],[]),
  ([(6,8)],[]),
  ([(0,14)],[]),
  ([(0,3)],[]),
  ([(2,4)],[]),
  ([(1,4)],[]),
  ([(0,2)],[]),
  ([(8,10)],[]),
  ([(10,12)],[]),
  ([(1,3)],[]),
  ([(12,14)],[]),
  ([(2,5),(4,8)],[((2,5),(4,8),word 0 1 2 5 6 7 8 4)]),
  ([(5,7),(3,6)],[((5,7),(3,6),word 0 1 2 3 6 7 5 4)]),
  ([(2,15),(0,12)],[((2,15),(0,12),word 0 12 13 14 15 2 3 4)]),
  ([(13,15),(1,14)],[((13,15),(1,14),word 0 15 13 14 1 2 3 4)]),
  ([(3,15),(2,6)],[((3,15),(2,6),word 3 4 5 6 2 1 0 15)]),
  ([(8,11),(11,15)],[((8,11),(11,15),word 0 15 11 8 7 6 5 4)]),
  ([(7,10),(10,14)],[((7,10),(10,14),word 0 15 14 10 7 6 5 4)]),
  ([(6,9),(9,13)],[((6,9),(9,13),word 0 15 14 13 9 6 5 4)]),
  ([(5,8),(8,12)],[((5,8),(8,12),word 0 15 14 13 12 8 5 4)]),
  ([(9,12),(5,9)],[((9,12),(5,9),word 0 15 14 13 12 9 5 4)]),
  ([(3,5),(4,7)],[((3,5),(4,7),word 0 1 2 3 5 6 7 4)]),
  ([(1,5),(2,14)],[((1,5),(2,14),word 2 3 4 5 1 0 15 14)]),
  ([(1,15),(0,13)],[((1,15),(0,13),word 0 13 14 15 1 2 3 4)]),
  ([(10,13),(6,10)],[((10,13),(6,10),word 0 15 14 13 10 6 5 4)]),
  ([(12,15),(7,11)],[((12,15),(7,11),word 0 15 12 11 7 6 5 4)]),
  ([(11,14)],[]),
]⟩
private theorem check4 : C8ThreeChordRims.check [2,3,4] (0,4) plan4 47 := by
  apply C8ThreeChordRims.check_of_reflection <;> decide +kernel

theorem lateStage16At2 : Stage 16 47 [2,3,4] [2,3] := by
  intro d old discarded
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at old discarded
  have cases : d=4 := by omega
  rcases cases with rfl
  · exact ⟨(0,4),plan4,rfl,rfl,check4⟩

#print axioms lateStage16At2
end Erdos556External.C8HamiltonPrune
