module
import all C8HamiltonPrune

/-! Christian Hissibini, private. Hamiltonian rim 20, chord elimination stage 3. -/
namespace Erdos556External.C8HamiltonPrune
open RamseyC9 ExteriorBlockReduction C8RimCover C8ThreeChordRims
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def plan4 : Plan 20 := ⟨[((1,17),word 1 2 3 4 0 19 18 17),((3,7),word 0 1 2 3 7 6 5 4)],[
  ([(2,4)],[]),
  ([(0,2)],[]),
  ([(12,15)],[]),
  ([(9,11)],[]),
  ([(13,15)],[]),
  ([(15,17)],[]),
  ([(14,17)],[]),
  ([(13,16)],[]),
  ([(0,18)],[]),
  ([(7,9)],[]),
  ([(12,14)],[]),
  ([(1,4)],[]),
  ([(11,14)],[]),
  ([(8,10)],[]),
  ([(10,13)],[]),
  ([(8,11)],[]),
  ([(15,18)],[]),
  ([(11,13)],[]),
  ([(6,8)],[]),
  ([(0,3)],[]),
  ([(1,3)],[]),
  ([(4,6)],[]),
  ([(16,18)],[]),
  ([(10,12)],[]),
  ([(7,10)],[]),
  ([(9,12)],[]),
  ([(14,16)],[]),
  ([(6,9)],[]),
  ([(2,19),(0,16)],[((2,19),(0,16),word 0 16 17 18 19 2 3 4)]),
  ([(17,19),(1,18)],[((17,19),(1,18),word 0 19 17 18 1 2 3 4)]),
  ([(2,5),(4,8)],[((2,5),(4,8),word 0 1 2 5 6 7 8 4)]),
  ([(14,18),(11,15)],[((14,18),(11,15),word 11 12 13 14 18 17 16 15)]),
  ([(13,17),(10,14)],[((13,17),(10,14),word 10 11 12 13 17 16 15 14)]),
  ([(7,11)],[]),
  ([(3,19),(2,6)],[((3,19),(2,6),word 3 4 5 6 2 1 0 19)]),
  ([(5,8)],[]),
  ([(16,19),(2,18)],[((16,19),(2,18),word 0 19 16 17 18 2 3 4)]),
  ([(1,5)],[]),
  ([(5,9),(8,12)],[((5,9),(8,12),word 5 6 7 8 12 11 10 9)]),
  ([(5,7),(3,6)],[((5,7),(3,6),word 0 1 2 3 6 7 5 4)]),
  ([(15,19),(12,16)],[((15,19),(12,16),word 12 13 14 15 19 18 17 16)]),
  ([(1,19),(0,17)],[((1,19),(0,17),word 0 17 18 19 1 2 3 4)]),
  ([(9,13),(6,10)],[((9,13),(6,10),word 6 7 8 9 13 12 11 10)]),
  ([(4,7),(3,5)],[((4,7),(3,5),word 0 1 2 3 5 6 7 4)]),
]⟩
private theorem check4 : C8ThreeChordRims.check [2,3,4] (0,4) plan4 66 := by
  apply C8ThreeChordRims.check_of_reflection <;> decide +kernel

theorem lateStage20At3 : Stage 20 66 [2,3,4] [2,3] := by
  intro d old discarded
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at old discarded
  have cases : d=4 := by omega
  rcases cases with rfl
  · exact ⟨(0,4),plan4,rfl,rfl,check4⟩

#print axioms lateStage20At3
end Erdos556External.C8HamiltonPrune
