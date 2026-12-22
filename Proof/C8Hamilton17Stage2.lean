module
import all C8HamiltonPrune

/-! Christian Hissibini, private. Hamiltonian rim 17, chord elimination stage 2. -/
namespace Erdos556External.C8HamiltonPrune
open RamseyC9 ExteriorBlockReduction C8RimCover C8ThreeChordRims
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def plan4 : Plan 17 := ⟨[((1,14),word 1 2 3 4 0 16 15 14),((3,7),word 0 1 2 3 7 6 5 4)],[
  ([(8,11)],[]),
  ([(9,11)],[]),
  ([(10,12)],[]),
  ([(4,6)],[]),
  ([(12,15)],[]),
  ([(2,4)],[]),
  ([(0,15)],[]),
  ([(0,2)],[]),
  ([(6,9)],[]),
  ([(12,14)],[]),
  ([(11,14)],[]),
  ([(6,8)],[]),
  ([(13,15)],[]),
  ([(10,13)],[]),
  ([(0,3)],[]),
  ([(7,9)],[]),
  ([(1,4)],[]),
  ([(9,12)],[]),
  ([(8,10)],[]),
  ([(11,13)],[]),
  ([(1,3)],[]),
  ([(7,10)],[]),
  ([(5,7),(3,6)],[((5,7),(3,6),word 0 1 2 3 6 7 5 4)]),
  ([(4,7),(3,5)],[((4,7),(3,5),word 0 1 2 3 5 6 7 4)]),
  ([(1,16),(0,14)],[((1,16),(0,14),word 0 14 15 16 1 2 3 4)]),
  ([(2,5),(4,8)],[((2,5),(4,8),word 0 1 2 5 6 7 8 4)]),
  ([(14,16),(1,15)],[((14,16),(1,15),word 0 16 14 15 1 2 3 4)]),
  ([(1,5),(2,15)],[((1,5),(2,15),word 2 3 4 5 1 0 16 15)]),
  ([(13,16)],[]),
  ([(5,8),(2,6)],[((5,8),(2,6),word 0 1 2 6 7 8 5 4)]),
  ([(2,16),(0,13)],[((2,16),(0,13),word 0 13 14 15 16 2 3 4)]),
  ([(3,16)],[]),
  ([(8,12),(5,9),(11,15)],[((8,12),(5,9),word 5 6 7 8 12 11 10 9),((8,12),(11,15),word 8 9 10 11 15 14 13 12),((5,9),(11,15),word 0 16 15 11 10 9 5 4)]),
  ([(10,14),(7,11)],[((10,14),(7,11),word 7 8 9 10 14 13 12 11)]),
  ([(12,16),(6,10),(9,13)],[((12,16),(6,10),word 0 16 12 11 10 6 5 4),((12,16),(9,13),word 9 10 11 12 16 15 14 13),((6,10),(9,13),word 6 7 8 9 13 12 11 10)]),
]⟩
private theorem check4 : C8ThreeChordRims.check [2,3,4] (0,4) plan4 54 := by
  apply C8ThreeChordRims.check_of_reflection <;> decide +kernel

theorem stage17At2 : Stage 17 54 [2,3,4] [2,3] := by
  intro d old discarded
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at old discarded
  have cases : d=4 := by omega
  rcases cases with rfl
  · exact ⟨(0,4),plan4,rfl,rfl,check4⟩

#print axioms stage17At2
end Erdos556External.C8HamiltonPrune
