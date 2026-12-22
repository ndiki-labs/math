module
import all C8HamiltonPrune

/-! Christian Hissibini, private. Hamiltonian rim 19, chord elimination stage 3. -/
namespace Erdos556External.C8HamiltonPrune
open RamseyC9 ExteriorBlockReduction C8RimCover C8ThreeChordRims
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def plan4 : Plan 19 := ⟨[((1,16),word 1 2 3 4 0 18 17 16),((3,7),word 0 1 2 3 7 6 5 4)],[
  ([(7,10)],[]),
  ([(1,4)],[]),
  ([(13,15)],[]),
  ([(4,6)],[]),
  ([(15,17)],[]),
  ([(13,16)],[]),
  ([(10,12)],[]),
  ([(2,4)],[]),
  ([(10,13)],[]),
  ([(9,12)],[]),
  ([(14,16)],[]),
  ([(6,8)],[]),
  ([(9,11)],[]),
  ([(11,14)],[]),
  ([(0,2)],[]),
  ([(12,14)],[]),
  ([(0,3)],[]),
  ([(0,17)],[]),
  ([(6,9)],[]),
  ([(12,15)],[]),
  ([(14,17)],[]),
  ([(8,11)],[]),
  ([(8,10)],[]),
  ([(1,3)],[]),
  ([(7,9)],[]),
  ([(11,13)],[]),
  ([(4,7),(3,5)],[((4,7),(3,5),word 0 1 2 3 5 6 7 4)]),
  ([(0,16),(1,18)],[((0,16),(1,18),word 0 16 17 18 1 2 3 4)]),
  ([(2,5),(4,8)],[((2,5),(4,8),word 0 1 2 5 6 7 8 4)]),
  ([(16,18),(1,17)],[((16,18),(1,17),word 0 18 16 17 1 2 3 4)]),
  ([(15,18),(2,17)],[((15,18),(2,17),word 0 18 15 16 17 2 3 4)]),
  ([(1,5)],[]),
  ([(5,7),(3,6)],[((5,7),(3,6),word 0 1 2 3 6 7 5 4)]),
  ([(5,8),(2,6)],[((5,8),(2,6),word 0 1 2 6 7 8 5 4)]),
  ([(6,10),(9,13)],[((6,10),(9,13),word 6 7 8 9 13 12 11 10)]),
  ([(13,17),(10,14)],[((13,17),(10,14),word 10 11 12 13 17 16 15 14)]),
  ([(7,11)],[]),
  ([(14,18),(11,15)],[((14,18),(11,15),word 11 12 13 14 18 17 16 15)]),
  ([(3,18),(0,15)],[((3,18),(0,15),word 0 1 2 3 18 17 16 15)]),
  ([(12,16)],[]),
  ([(2,18)],[]),
  ([(8,12),(5,9)],[((8,12),(5,9),word 5 6 7 8 12 11 10 9)]),
]⟩
private theorem check4 : C8ThreeChordRims.check [2,3,4] (0,4) plan4 62 := by
  apply C8ThreeChordRims.check_of_reflection <;> decide +kernel

theorem stage19At3 : Stage 19 62 [2,3,4] [2,3] := by
  intro d old discarded
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at old discarded
  have cases : d=4 := by omega
  rcases cases with rfl
  · exact ⟨(0,4),plan4,rfl,rfl,check4⟩

#print axioms stage19At3
end Erdos556External.C8HamiltonPrune
