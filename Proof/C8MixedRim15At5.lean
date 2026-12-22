module
import all C8MixedRimCover
import all C8SharedRim15

/-! Christian Hissibini, private. Checked attachment certificate schedule. -/
namespace Erdos556External.C8MixedRimCover
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def p0 : List (Fin 15) := [0,2,4,7,12]
private def cover0 : C8AdaptiveRimCover.Plan 15 := ⟨[⟨4,12,(0,2),2,true,false⟩,⟨2,12,(0,4),2,false,false⟩,⟨7,12,(0,5),2,true,false⟩,⟨4,12,(0,6),2,false,false⟩,⟨7,12,(0,9),2,false,false⟩,⟨2,7,(0,10),2,true,false⟩,⟨4,12,(0,11),4,true,true⟩,⟨0,7,(0,12),0,false,false⟩,⟨4,12,(0,13),4,true,false⟩,⟨4,12,(1,3),1,true,false⟩,⟨4,12,(1,5),1,false,false⟩,⟨7,12,(1,6),1,true,false⟩,⟨4,12,(1,10),3,true,true⟩,⟨2,7,(1,11),1,true,false⟩,⟨0,4,(1,13),2,true,true⟩,⟨4,12,(1,14),3,true,false⟩,⟨4,12,(2,4),0,false,false⟩,⟨7,12,(2,7),0,false,false⟩,⟨7,12,(2,12),5,true,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨0,4,(3,6),3,false,false⟩,⟨4,12,(3,8),1,true,true⟩,⟨0,7,(3,9),3,false,false⟩,⟨7,12,(3,13),4,true,false⟩,⟨0,12,(3,14),3,false,false⟩,⟨0,7,(4,6),4,false,true⟩,⟨4,12,(4,7),0,false,true⟩,⟨0,7,(4,8),4,false,false⟩,⟨2,12,(4,9),2,false,true⟩,⟨7,12,(4,10),3,true,true⟩,⟨0,12,(4,13),4,false,false⟩,⟨7,12,(4,14),3,true,false⟩,⟨0,7,(5,7),5,false,false⟩,⟨4,12,(5,8),1,false,true⟩,⟨7,12,(5,9),2,true,true⟩,⟨2,12,(5,10),3,false,true⟩,⟨4,7,(5,11),1,false,false⟩,⟨2,12,(5,14),3,false,false⟩,⟨7,12,(6,8),1,true,true⟩,⟨4,12,(6,9),2,false,true⟩,⟨4,7,(6,10),2,false,false⟩,⟨2,12,(6,11),4,false,true⟩,⟨0,4,(6,12),3,true,false⟩,⟨4,12,(7,10),3,false,true⟩,⟨2,12,(7,12),5,false,false⟩,⟨0,4,(7,13),2,true,false⟩,⟨4,12,(8,11),4,false,true⟩,⟨4,12,(8,13),4,false,false⟩,⟨0,12,(8,14),1,true,true⟩,⟨4,12,(9,12),5,false,false⟩,⟨0,12,(9,13),2,true,true⟩,⟨2,7,(9,14),3,true,false⟩,⟨0,7,(10,13),2,true,false⟩,⟨7,12,(10,14),3,false,false⟩,⟨7,12,(11,13),4,false,false⟩,⟨0,7,(11,14),1,true,false⟩,⟨4,12,(12,14),5,true,false⟩],[
  ([(2,11),(2,5)],[.inl ((2,11),(2,5),C8RimCover.word 5 6 7 8 9 10 11 2)]),
  ([(2,8),(2,14)],[.inl ((2,8),(2,14),C8RimCover.word 8 9 10 11 12 13 14 2)]),
  ([(8,10)],[]),
  ([(3,7)],[]),
  ([(3,12)],[]),
  ([(8,12)],[]),
  ([(7,11)],[]),
  ([(0,3)],[]),
  ([(1,7)],[]),
  ([(10,12)],[]),
  ([(1,4)],[]),
  ([(9,11)],[]),
  ([(2,13)],[]),
  ([(7,9)],[]),
  ([(1,12)],[]),
  ([(2,6)],[]),
]⟩
private theorem check0 : C8AdaptiveRimCover.Checked p0 cover0 31 := by
  constructor <;> decide +kernel

private def p1 : List (Fin 15) := [0,2,5,7,10]
private def cover1 : C8AdaptiveRimCover.Plan 15 := ⟨[⟨2,10,(0,2),0,false,false⟩,⟨2,7,(0,4),2,true,true⟩,⟨5,10,(0,5),0,false,false⟩,⟨5,10,(0,10),5,true,false⟩,⟨0,7,(0,12),0,false,false⟩,⟨2,10,(0,13),2,true,false⟩,⟨2,7,(1,3),1,true,true⟩,⟨5,7,(1,6),4,true,true⟩,⟨5,10,(1,11),4,true,false⟩,⟨2,10,(1,14),1,true,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨2,10,(2,5),0,false,true⟩,⟨0,10,(2,7),2,false,true⟩,⟨5,10,(2,8),3,true,true⟩,⟨5,10,(2,12),3,true,false⟩,⟨0,10,(2,13),2,false,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨2,10,(3,6),1,false,true⟩,⟨5,10,(3,7),2,true,true⟩,⟨0,10,(3,8),3,false,true⟩,⟨7,10,(3,9),4,true,true⟩,⟨0,10,(3,12),3,false,false⟩,⟨5,10,(3,13),2,true,false⟩,⟨2,10,(3,14),1,false,false⟩,⟨5,10,(4,6),1,true,true⟩,⟨2,10,(4,7),2,false,true⟩,⟨7,10,(4,8),3,true,true⟩,⟨0,10,(4,9),4,false,true⟩,⟨2,7,(4,10),2,false,false⟩,⟨2,10,(4,13),2,false,false⟩,⟨5,10,(4,14),1,true,false⟩,⟨0,7,(5,7),5,false,false⟩,⟨2,10,(5,8),3,false,true⟩,⟨2,7,(5,9),3,false,false⟩,⟨0,10,(5,10),5,false,false⟩,⟨2,7,(5,14),3,true,true⟩,⟨2,7,(6,8),4,false,false⟩,⟨2,10,(6,9),4,false,true⟩,⟨5,7,(6,11),1,false,false⟩,⟨2,10,(7,10),5,false,false⟩,⟨2,7,(7,12),5,true,false⟩,⟨5,10,(7,13),2,false,false⟩,⟨0,7,(8,11),4,true,false⟩,⟨5,10,(8,12),3,false,false⟩,⟨2,7,(8,13),4,true,false⟩,⟨7,10,(8,14),1,false,false⟩,⟨5,10,(9,11),4,false,false⟩,⟨0,7,(9,12),3,true,false⟩,⟨7,10,(9,13),2,false,false⟩,⟨2,7,(9,14),3,true,false⟩,⟨2,10,(10,12),5,true,false⟩,⟨0,7,(10,13),2,true,false⟩,⟨2,10,(11,13),4,true,false⟩,⟨0,7,(11,14),1,true,false⟩,⟨2,10,(12,14),3,true,false⟩],[
  ([(0,11)],[]),
  ([(7,9)],[]),
  ([(2,6)],[]),
  ([(1,5)],[]),
  ([(2,11)],[]),
  ([(0,6)],[]),
  ([(1,12)],[]),
  ([(6,10)],[]),
  ([(8,10),(0,9)],[.inl ((8,10),(0,9),C8RimCover.word 8 9 0 14 13 12 11 10)]),
  ([(1,7),(1,13)],[.inl ((1,7),(1,13),C8RimCover.word 7 8 9 10 11 12 13 1)]),
  ([(1,10),(1,4)],[.inl ((1,10),(1,4),C8RimCover.word 4 5 6 7 8 9 10 1)]),
  ([(7,11),(10,14)],[.inl ((7,11),(10,14),C8RimCover.word 7 8 9 10 14 13 12 11)]),
  ([(2,14),(5,11)],[.inl ((2,14),(5,11),C8RimCover.word 2 3 4 5 11 12 13 14)]),
  ([(0,3),(6,12)],[.inl ((0,3),(6,12),C8RimCover.word 3 4 5 6 12 13 14 0)]),
]⟩
private theorem check1 : C8AdaptiveRimCover.Checked p1 cover1 31 := by
  constructor <;> decide +kernel

private def p2 : List (Fin 15) := [0,2,5,7,12]
private def cover2 : C8AdaptiveRimCover.Plan 15 := ⟨[⟨0,7,(0,2),0,false,true⟩,⟨5,12,(0,3),2,true,false⟩,⟨2,12,(0,4),2,false,false⟩,⟨7,12,(0,5),2,true,false⟩,⟨7,12,(0,9),2,false,false⟩,⟨2,7,(0,10),2,true,false⟩,⟨5,12,(0,12),5,true,false⟩,⟨2,12,(1,3),1,false,false⟩,⟨5,12,(1,4),1,true,false⟩,⟨7,12,(1,6),1,true,false⟩,⟨5,12,(1,11),4,true,true⟩,⟨5,12,(1,13),4,true,false⟩,⟨0,5,(1,14),1,true,true⟩,⟨0,7,(2,4),2,false,true⟩,⟨5,12,(2,5),0,false,false⟩,⟨7,12,(2,7),0,false,false⟩,⟨0,5,(2,8),2,false,false⟩,⟨7,12,(2,12),5,true,false⟩,⟨0,5,(2,13),2,true,true⟩,⟨5,12,(2,14),3,true,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨0,5,(3,7),3,false,false⟩,⟨2,12,(3,8),1,false,true⟩,⟨5,12,(3,9),2,true,true⟩,⟨0,5,(3,12),3,true,true⟩,⟨7,12,(3,13),4,true,false⟩,⟨2,5,(3,14),3,true,true⟩,⟨0,7,(4,6),4,false,true⟩,⟨5,12,(4,8),1,true,true⟩,⟨2,12,(4,9),2,false,true⟩,⟨7,12,(4,10),3,true,true⟩,⟨2,5,(4,13),4,true,true⟩,⟨7,12,(4,14),3,true,false⟩,⟨5,12,(5,7),0,false,true⟩,⟨7,12,(5,9),2,true,true⟩,⟨2,12,(5,10),3,false,true⟩,⟨2,12,(5,14),3,false,false⟩,⟨7,12,(6,8),1,true,true⟩,⟨5,7,(6,11),1,false,false⟩,⟨5,12,(7,9),2,false,true⟩,⟨0,7,(7,10),5,true,false⟩,⟨2,12,(7,12),5,false,false⟩,⟨5,12,(8,10),3,false,true⟩,⟨0,7,(8,11),4,true,false⟩,⟨2,7,(8,13),4,true,false⟩,⟨5,12,(8,14),3,false,false⟩,⟨5,12,(9,11),4,false,true⟩,⟨0,7,(9,12),3,true,false⟩,⟨5,12,(9,13),4,false,false⟩,⟨2,7,(9,14),3,true,false⟩,⟨5,12,(10,12),5,false,false⟩,⟨0,7,(10,13),2,true,false⟩,⟨7,12,(10,14),3,false,false⟩,⟨7,12,(11,13),4,false,false⟩,⟨0,7,(11,14),1,true,false⟩],[
  ([(2,6)],[]),
  ([(7,11)],[]),
  ([(1,12)],[]),
  ([(1,7)],[]),
  ([(0,13)],[]),
  ([(1,5)],[]),
  ([(6,10)],[]),
  ([(5,11)],[]),
  ([(12,14),(7,13)],[.inl ((12,14),(7,13),C8RimCover.word 7 8 9 10 11 12 14 13)]),
  ([(6,12),(3,6)],[.inl ((6,12),(3,6),C8RimCover.word 12 13 14 0 1 2 3 6)]),
  ([(0,6),(6,9)],[.inl ((0,6),(6,9),C8RimCover.word 9 10 11 12 13 14 0 6)]),
  ([(0,11),(8,12)],[.inl ((0,11),(8,12),C8RimCover.word 8 9 10 11 0 14 13 12)]),
  ([(2,11),(5,8)],[.inl ((2,11),(5,8),C8RimCover.word 2 3 4 5 8 9 10 11)]),
  ([(4,7),(1,10)],[.inl ((4,7),(1,10),C8RimCover.word 1 2 3 4 7 8 9 10)]),
]⟩
private theorem check2 : C8AdaptiveRimCover.Checked p2 cover2 31 := by
  constructor <;> decide +kernel

private def p3 : List (Fin 15) := [0,2,5,10,12]
private def cover3 : C8AdaptiveRimCover.Plan 15 := ⟨[⟨2,10,(0,2),0,false,false⟩,⟨5,12,(0,3),2,true,false⟩,⟨2,12,(0,4),2,false,false⟩,⟨5,10,(0,5),0,false,false⟩,⟨2,12,(0,9),2,true,true⟩,⟨5,10,(0,10),5,true,false⟩,⟨5,12,(0,12),5,true,false⟩,⟨2,10,(0,13),2,true,false⟩,⟨2,12,(1,3),1,false,false⟩,⟨5,12,(1,4),1,true,false⟩,⟨5,12,(1,6),1,false,false⟩,⟨10,12,(1,11),1,false,false⟩,⟨5,12,(1,13),4,true,false⟩,⟨2,10,(1,14),1,true,false⟩,⟨5,12,(2,5),0,false,false⟩,⟨2,12,(2,7),0,false,true⟩,⟨5,10,(2,8),3,true,true⟩,⟨5,10,(2,12),3,true,false⟩,⟨0,10,(2,13),2,false,false⟩,⟨5,12,(2,14),3,true,false⟩,⟨2,10,(3,6),1,false,true⟩,⟨5,10,(3,7),2,true,true⟩,⟨2,12,(3,8),1,false,true⟩,⟨5,12,(3,9),2,true,true⟩,⟨0,10,(3,12),3,false,false⟩,⟨5,10,(3,13),2,true,false⟩,⟨2,10,(3,14),1,false,false⟩,⟨5,10,(4,6),1,true,true⟩,⟨2,10,(4,7),2,false,true⟩,⟨5,12,(4,8),1,true,true⟩,⟨2,12,(4,9),2,false,true⟩,⟨2,10,(4,13),2,false,false⟩,⟨5,10,(4,14),1,true,false⟩,⟨5,12,(5,7),0,false,true⟩,⟨2,10,(5,8),3,false,true⟩,⟨2,12,(5,10),3,false,true⟩,⟨2,12,(5,14),3,false,false⟩,⟨5,12,(6,8),1,false,true⟩,⟨2,10,(6,9),4,false,true⟩,⟨10,12,(6,11),4,true,true⟩,⟨5,12,(7,9),2,false,true⟩,⟨2,10,(7,10),5,false,false⟩,⟨2,12,(7,12),5,false,false⟩,⟨5,10,(7,13),2,false,false⟩,⟨5,12,(8,10),3,false,true⟩,⟨5,10,(8,12),3,false,false⟩,⟨0,5,(8,13),2,true,false⟩,⟨5,12,(8,14),3,false,false⟩,⟨5,12,(9,11),4,false,true⟩,⟨5,12,(9,13),4,false,false⟩,⟨0,5,(9,14),1,true,false⟩,⟨5,12,(10,12),5,false,false⟩,⟨2,12,(10,14),3,true,true⟩,⟨2,12,(11,13),4,true,true⟩,⟨2,10,(12,14),3,true,false⟩],[
  ([(1,12)],[]),
  ([(6,12)],[]),
  ([(1,10)],[]),
  ([(7,11)],[]),
  ([(6,10)],[]),
  ([(0,11)],[]),
  ([(1,5)],[]),
  ([(2,4)],[]),
  ([(2,11),(8,11)],[.inl ((2,11),(8,11),C8RimCover.word 2 3 4 5 6 7 8 11)]),
  ([(3,5),(4,10)],[.inl ((3,5),(4,10),C8RimCover.word 3 4 10 9 8 7 6 5)]),
  ([(5,11),(11,14)],[.inl ((5,11),(11,14),C8RimCover.word 14 0 1 2 3 4 5 11)]),
  ([(2,6),(5,9)],[.inl ((2,6),(5,9),C8RimCover.word 2 3 4 5 9 8 7 6)]),
  ([(1,7),(9,12)],[.inl ((1,7),(9,12),C8RimCover.word 7 8 9 12 13 14 0 1)]),
  ([(0,6),(10,13)],[.inl ((0,6),(10,13),C8RimCover.word 6 7 8 9 10 13 14 0)]),
]⟩
private theorem check3 : C8AdaptiveRimCover.Checked p3 cover3 31 := by
  constructor <;> decide +kernel

private def p4 : List (Fin 15) := [0,2,5,10,13]
private def cover4 : C8AdaptiveRimCover.Plan 15 := ⟨[⟨5,13,(0,2),3,true,false⟩,⟨5,10,(0,5),0,false,false⟩,⟨5,10,(0,10),5,true,false⟩,⟨5,13,(0,13),5,true,false⟩,⟨5,13,(1,3),2,true,false⟩,⟨2,13,(1,4),2,false,false⟩,⟨2,10,(1,6),1,true,true⟩,⟨5,13,(1,7),2,false,false⟩,⟨5,10,(1,11),4,true,false⟩,⟨10,13,(1,12),2,false,false⟩,⟨5,13,(1,14),4,true,false⟩,⟨5,13,(2,4),1,true,false⟩,⟨2,10,(2,5),0,false,true⟩,⟨5,13,(2,6),1,false,false⟩,⟨0,10,(2,7),2,false,true⟩,⟨5,10,(2,8),3,true,true⟩,⟨10,13,(2,11),1,false,false⟩,⟨5,10,(2,12),3,true,false⟩,⟨0,10,(2,13),2,false,false⟩,⟨5,13,(3,5),0,false,false⟩,⟨2,10,(3,6),1,false,true⟩,⟨5,10,(3,7),2,true,true⟩,⟨0,10,(3,8),3,false,true⟩,⟨2,13,(3,9),1,false,true⟩,⟨0,10,(3,12),3,false,false⟩,⟨5,10,(3,13),2,true,false⟩,⟨2,10,(3,14),1,false,false⟩,⟨5,10,(4,6),1,true,true⟩,⟨2,10,(4,7),2,false,true⟩,⟨2,5,(4,8),2,false,false⟩,⟨5,13,(4,9),1,true,true⟩,⟨2,13,(4,10),2,false,true⟩,⟨2,10,(4,13),2,false,false⟩,⟨5,10,(4,14),1,true,false⟩,⟨5,13,(5,8),0,false,true⟩,⟨0,10,(5,10),5,false,false⟩,⟨2,13,(5,11),3,false,true⟩,⟨5,13,(6,9),1,false,true⟩,⟨2,10,(6,11),4,false,false⟩,⟨10,13,(6,12),4,true,true⟩,⟨5,13,(7,10),2,false,true⟩,⟨10,13,(7,11),3,true,true⟩,⟨0,5,(7,12),3,true,false⟩,⟨5,10,(7,13),2,false,false⟩,⟨5,13,(8,11),3,false,true⟩,⟨5,10,(8,12),3,false,false⟩,⟨0,5,(8,13),2,true,false⟩,⟨2,10,(8,14),3,true,true⟩,⟨5,10,(9,11),4,false,false⟩,⟨5,13,(9,12),4,false,true⟩,⟨2,10,(9,13),4,true,true⟩,⟨5,13,(9,14),4,false,false⟩,⟨2,10,(10,12),5,true,false⟩,⟨5,13,(10,13),5,false,false⟩,⟨2,10,(11,13),4,true,false⟩,⟨2,13,(11,14),3,true,true⟩,⟨2,10,(12,14),3,true,false⟩],[
  ([(0,6),(0,12)],[.inl ((0,6),(0,12),C8RimCover.word 6 7 8 9 10 11 12 0)]),
  ([(0,9),(0,3)],[.inl ((0,9),(0,3),C8RimCover.word 3 4 5 6 7 8 9 0)]),
  ([(7,9)],[]),
  ([(5,9)],[]),
  ([(5,14)],[]),
  ([(8,10)],[]),
  ([(6,10)],[]),
  ([(0,4)],[]),
  ([(1,10)],[]),
  ([(10,14)],[]),
  ([(1,5)],[]),
  ([(0,11)],[]),
  ([(5,7)],[]),
  ([(6,8)],[]),
  ([(1,13)],[]),
  ([(2,14)],[]),
]⟩
private theorem check4 : C8AdaptiveRimCover.Checked p4 cover4 31 := by
  constructor <;> decide +kernel

private def p5 : List (Fin 15) := [0,2,7,10,12]
private def cover5 : C8AdaptiveRimCover.Plan 15 := ⟨[⟨2,10,(0,2),0,false,false⟩,⟨2,12,(0,4),2,false,false⟩,⟨7,12,(0,5),2,true,false⟩,⟨7,12,(0,9),2,false,false⟩,⟨2,7,(0,10),2,true,false⟩,⟨0,7,(0,12),0,false,false⟩,⟨2,10,(0,13),2,true,false⟩,⟨2,12,(1,3),1,false,false⟩,⟨7,12,(1,6),1,true,false⟩,⟨10,12,(1,11),1,false,false⟩,⟨2,10,(1,14),1,true,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨2,10,(2,5),0,false,true⟩,⟨7,12,(2,7),0,false,false⟩,⟨7,12,(2,12),5,true,false⟩,⟨0,10,(2,13),2,false,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨2,10,(3,6),1,false,true⟩,⟨2,12,(3,8),1,false,true⟩,⟨7,10,(3,9),4,true,true⟩,⟨0,10,(3,12),3,false,false⟩,⟨7,12,(3,13),4,true,false⟩,⟨2,10,(3,14),1,false,false⟩,⟨0,7,(4,6),4,false,true⟩,⟨2,10,(4,7),2,false,true⟩,⟨7,10,(4,8),3,true,true⟩,⟨2,12,(4,9),2,false,true⟩,⟨7,12,(4,10),3,true,true⟩,⟨2,10,(4,13),2,false,false⟩,⟨7,12,(4,14),3,true,false⟩,⟨0,7,(5,7),5,false,false⟩,⟨2,10,(5,8),3,false,true⟩,⟨7,12,(5,9),2,true,true⟩,⟨2,12,(5,10),3,false,true⟩,⟨2,12,(5,14),3,false,false⟩,⟨7,12,(6,8),1,true,true⟩,⟨2,10,(6,9),4,false,true⟩,⟨10,12,(6,11),4,true,true⟩,⟨2,10,(7,10),5,false,false⟩,⟨2,12,(7,12),5,false,false⟩,⟨0,10,(7,13),2,true,true⟩,⟨0,7,(8,11),4,true,false⟩,⟨0,10,(8,12),3,true,true⟩,⟨2,7,(8,13),4,true,false⟩,⟨7,10,(8,14),1,false,false⟩,⟨0,10,(9,11),4,true,true⟩,⟨0,7,(9,12),3,true,false⟩,⟨7,10,(9,13),2,false,false⟩,⟨2,7,(9,14),3,true,false⟩,⟨2,10,(10,12),5,true,false⟩,⟨0,7,(10,13),2,true,false⟩,⟨7,12,(10,14),3,false,false⟩,⟨7,12,(11,13),4,false,false⟩,⟨0,7,(11,14),1,true,false⟩,⟨2,10,(12,14),3,true,false⟩],[
  ([(0,11)],[]),
  ([(8,10)],[]),
  ([(7,11)],[]),
  ([(2,11)],[]),
  ([(2,6)],[]),
  ([(0,6)],[]),
  ([(1,12)],[]),
  ([(1,5)],[]),
  ([(7,9),(2,8)],[.inl ((7,9),(2,8),C8RimCover.word 2 3 4 5 6 7 9 8)]),
  ([(1,10),(1,4)],[.inl ((1,10),(1,4),C8RimCover.word 4 5 6 7 8 9 10 1)]),
  ([(6,10),(3,7)],[.inl ((6,10),(3,7),C8RimCover.word 3 4 5 6 10 9 8 7)]),
  ([(1,7),(1,13)],[.inl ((1,7),(1,13),C8RimCover.word 7 8 9 10 11 12 13 1)]),
  ([(2,14),(5,11)],[.inl ((2,14),(5,11),C8RimCover.word 2 3 4 5 11 12 13 14)]),
  ([(0,3),(6,12)],[.inl ((0,3),(6,12),C8RimCover.word 3 4 5 6 12 13 14 0)]),
]⟩
private theorem check5 : C8AdaptiveRimCover.Checked p5 cover5 31 := by
  constructor <;> decide +kernel

private def p6 : List (Fin 15) := [0,3,5,7,10]
private def cover6 : C8AdaptiveRimCover.Plan 15 := ⟨[⟨0,7,(0,2),0,false,true⟩,⟨3,10,(0,3),0,false,false⟩,⟨5,10,(0,5),0,false,false⟩,⟨3,7,(0,9),3,true,false⟩,⟨5,10,(0,10),5,true,false⟩,⟨3,10,(0,12),3,true,false⟩,⟨0,7,(1,3),1,false,true⟩,⟨3,7,(1,4),2,true,true⟩,⟨5,7,(1,6),4,true,true⟩,⟨3,10,(1,7),2,true,true⟩,⟨3,7,(1,10),2,true,false⟩,⟨5,10,(1,11),4,true,false⟩,⟨0,3,(1,12),3,true,true⟩,⟨3,10,(1,13),2,true,false⟩,⟨0,10,(1,14),1,false,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨3,10,(2,6),1,true,true⟩,⟨0,10,(2,7),2,false,true⟩,⟨5,10,(2,8),3,true,true⟩,⟨3,7,(2,11),1,true,false⟩,⟨5,10,(2,12),3,true,false⟩,⟨0,10,(2,13),2,false,false⟩,⟨3,10,(2,14),1,true,false⟩,⟨3,10,(3,5),0,false,true⟩,⟨5,10,(3,7),2,true,true⟩,⟨0,10,(3,8),3,false,true⟩,⟨7,10,(3,9),4,true,true⟩,⟨3,7,(3,12),0,false,false⟩,⟨5,10,(3,13),2,true,false⟩,⟨0,7,(3,14),1,true,true⟩,⟨5,10,(4,6),1,true,true⟩,⟨7,10,(4,8),3,true,true⟩,⟨3,5,(4,9),1,false,false⟩,⟨0,7,(4,13),2,true,true⟩,⟨5,10,(4,14),1,true,false⟩,⟨3,10,(5,7),2,false,true⟩,⟨3,7,(5,10),2,false,false⟩,⟨3,10,(6,8),3,false,true⟩,⟨3,7,(6,9),3,false,false⟩,⟨5,7,(6,11),1,false,false⟩,⟨3,10,(6,12),3,false,false⟩,⟨3,10,(7,9),4,false,true⟩,⟨0,7,(7,10),5,true,false⟩,⟨3,10,(7,11),4,false,false⟩,⟨0,5,(7,12),3,true,false⟩,⟨5,10,(7,13),2,false,false⟩,⟨3,10,(8,10),5,false,false⟩,⟨0,7,(8,11),4,true,false⟩,⟨5,10,(8,12),3,false,false⟩,⟨0,5,(8,13),2,true,false⟩,⟨7,10,(8,14),1,false,false⟩,⟨5,10,(9,11),4,false,false⟩,⟨0,7,(9,12),3,true,false⟩,⟨7,10,(9,13),2,false,false⟩,⟨3,10,(9,14),4,true,true⟩,⟨3,10,(10,13),5,true,false⟩,⟨3,10,(11,14),4,true,false⟩],[
  ([(5,14),(0,13)],[.inl ((5,14),(0,13),C8RimCover.word 0 1 2 3 4 5 14 13)]),
  ([(5,11),(2,5)],[.inl ((5,11),(2,5),C8RimCover.word 11 12 13 14 0 1 2 5)]),
  ([(5,9)],[]),
  ([(3,6)],[]),
  ([(4,7)],[]),
  ([(6,10)],[]),
  ([(5,8)],[]),
  ([(0,4)],[]),
  ([(10,14)],[]),
  ([(10,12)],[]),
  ([(0,11)],[]),
  ([(0,6)],[]),
  ([(1,5)],[]),
  ([(4,10)],[]),
  ([(11,13)],[]),
  ([(12,14)],[]),
]⟩
private theorem check6 : C8AdaptiveRimCover.Checked p6 cover6 31 := by
  constructor <;> decide +kernel

private def p7 : List (Fin 15) := [0,3,5,8,10]
private def cover7 : C8AdaptiveRimCover.Plan 15 := ⟨[⟨3,10,(0,3),0,false,false⟩,⟨5,10,(0,5),0,false,false⟩,⟨3,8,(0,6),3,true,true⟩,⟨5,10,(0,10),5,true,false⟩,⟨3,10,(0,12),3,true,false⟩,⟨0,8,(0,13),0,false,false⟩,⟨0,8,(1,4),1,false,true⟩,⟨3,8,(1,5),2,true,true⟩,⟨0,10,(1,6),1,false,true⟩,⟨5,8,(1,7),4,true,true⟩,⟨5,10,(1,11),4,true,false⟩,⟨0,8,(1,12),1,false,false⟩,⟨3,10,(1,13),2,true,false⟩,⟨0,10,(1,14),1,false,false⟩,⟨3,8,(2,4),1,true,true⟩,⟨0,8,(2,5),2,false,true⟩,⟨5,8,(2,6),3,true,true⟩,⟨0,10,(2,7),2,false,true⟩,⟨5,10,(2,8),3,true,true⟩,⟨0,8,(2,11),2,false,false⟩,⟨5,10,(2,12),3,true,false⟩,⟨0,10,(2,13),2,false,false⟩,⟨3,10,(2,14),1,true,false⟩,⟨3,10,(3,5),0,false,true⟩,⟨0,8,(3,6),3,false,true⟩,⟨5,10,(3,7),2,true,true⟩,⟨0,10,(3,8),3,false,true⟩,⟨0,10,(3,12),3,false,false⟩,⟨5,10,(3,13),2,true,false⟩,⟨5,10,(4,6),1,true,true⟩,⟨0,8,(4,7),4,false,true⟩,⟨8,10,(4,9),4,true,true⟩,⟨5,10,(4,14),1,true,false⟩,⟨3,10,(5,7),2,false,true⟩,⟨0,8,(5,8),5,false,false⟩,⟨0,10,(5,10),5,false,false⟩,⟨3,8,(5,11),2,false,false⟩,⟨3,10,(6,8),3,false,true⟩,⟨3,8,(6,10),3,false,false⟩,⟨0,5,(6,11),4,true,false⟩,⟨5,8,(6,12),1,false,false⟩,⟨3,10,(7,9),4,false,true⟩,⟨5,8,(7,11),2,false,false⟩,⟨0,5,(7,12),3,true,false⟩,⟨5,10,(7,13),2,false,false⟩,⟨3,10,(8,10),5,false,false⟩,⟨5,10,(8,12),3,false,false⟩,⟨3,8,(8,13),5,true,false⟩,⟨5,10,(9,11),4,false,false⟩,⟨8,10,(9,14),1,false,false⟩,⟨0,8,(10,12),3,true,false⟩,⟨3,10,(10,13),5,true,false⟩,⟨0,8,(11,13),2,true,false⟩,⟨3,10,(11,14),4,true,false⟩,⟨0,8,(12,14),1,true,false⟩],[
  ([(1,3)],[]),
  ([(4,10)],[]),
  ([(10,14)],[]),
  ([(4,8)],[]),
  ([(0,4)],[]),
  ([(8,14)],[]),
  ([(5,9)],[]),
  ([(9,13)],[]),
  ([(0,9),(6,9)],[.inl ((0,9),(6,9),C8RimCover.word 0 1 2 3 4 5 6 9)]),
  ([(3,9),(9,12)],[.inl ((3,9),(9,12),C8RimCover.word 12 13 14 0 1 2 3 9)]),
  ([(0,2),(1,10)],[.inl ((0,2),(1,10),C8RimCover.word 1 2 0 14 13 12 11 10)]),
  ([(3,14),(0,11)],[.inl ((3,14),(0,11),C8RimCover.word 0 1 2 3 14 13 12 11)]),
  ([(8,11),(5,14)],[.inl ((8,11),(5,14),C8RimCover.word 5 6 7 8 11 12 13 14)]),
  ([(4,13),(7,10)],[.inl ((4,13),(7,10),C8RimCover.word 4 5 6 7 10 11 12 13)]),
]⟩
private theorem check7 : C8AdaptiveRimCover.Checked p7 cover7 31 := by
  constructor <;> decide +kernel

private def p8 : List (Fin 15) := [0,3,5,8,13]
private def cover8 : C8AdaptiveRimCover.Plan 15 := ⟨[⟨5,13,(0,2),3,true,false⟩,⟨0,8,(0,3),0,false,true⟩,⟨8,13,(0,5),3,true,false⟩,⟨3,13,(0,6),3,false,false⟩,⟨3,8,(0,10),3,true,false⟩,⟨8,13,(0,11),3,false,false⟩,⟨5,13,(0,13),5,true,false⟩,⟨5,13,(1,3),2,true,false⟩,⟨0,8,(1,4),1,false,true⟩,⟨3,13,(1,5),2,false,false⟩,⟨8,13,(1,6),2,true,false⟩,⟨5,13,(1,7),2,false,false⟩,⟨8,13,(1,10),2,false,false⟩,⟨3,8,(1,11),2,true,false⟩,⟨5,13,(1,12),4,true,true⟩,⟨5,13,(1,14),4,true,false⟩,⟨5,13,(2,4),1,true,false⟩,⟨0,8,(2,5),2,false,true⟩,⟨5,13,(2,6),1,false,false⟩,⟨8,13,(2,7),1,true,false⟩,⟨0,5,(2,8),2,false,false⟩,⟨5,13,(2,11),3,true,true⟩,⟨3,8,(2,12),1,true,false⟩,⟨0,5,(2,13),2,true,true⟩,⟨5,13,(3,5),0,false,false⟩,⟨0,8,(3,6),3,false,true⟩,⟨0,5,(3,7),3,false,false⟩,⟨8,13,(3,8),0,false,false⟩,⟨0,5,(3,12),3,true,true⟩,⟨8,13,(3,13),5,true,false⟩,⟨0,5,(4,6),4,false,false⟩,⟨0,8,(4,7),4,false,true⟩,⟨5,13,(4,9),1,true,true⟩,⟨8,13,(4,14),4,true,false⟩,⟨5,13,(5,8),0,false,true⟩,⟨3,13,(5,10),2,false,true⟩,⟨8,13,(5,11),3,true,true⟩,⟨5,13,(6,9),1,false,true⟩,⟨8,13,(6,10),2,true,true⟩,⟨3,13,(6,11),3,false,true⟩,⟨5,8,(6,12),1,false,false⟩,⟨8,13,(7,9),1,true,true⟩,⟨5,13,(7,10),2,false,true⟩,⟨5,8,(7,11),2,false,false⟩,⟨3,13,(7,12),4,false,true⟩,⟨0,8,(8,10),5,true,false⟩,⟨5,13,(8,11),3,false,true⟩,⟨3,13,(8,13),5,false,false⟩,⟨0,8,(9,11),4,true,false⟩,⟨5,13,(9,12),4,false,true⟩,⟨5,13,(9,14),4,false,false⟩,⟨0,8,(10,12),3,true,false⟩,⟨5,13,(10,13),5,false,false⟩,⟨0,8,(11,13),2,true,false⟩,⟨8,13,(12,14),4,false,false⟩],[
  ([(4,13)],[]),
  ([(10,14)],[]),
  ([(3,14)],[]),
  ([(5,7)],[]),
  ([(4,8)],[]),
  ([(0,4)],[]),
  ([(9,13)],[]),
  ([(0,9)],[]),
  ([(8,14),(2,14)],[.inl ((8,14),(2,14),C8RimCover.word 2 3 4 5 6 7 8 14)]),
  ([(6,8),(7,13)],[.inl ((6,8),(7,13),C8RimCover.word 6 7 13 12 11 10 9 8)]),
  ([(5,14),(11,14)],[.inl ((5,14),(11,14),C8RimCover.word 5 6 7 8 9 10 11 14)]),
  ([(5,9),(8,12)],[.inl ((5,9),(8,12),C8RimCover.word 5 6 7 8 12 11 10 9)]),
  ([(1,13),(3,9)],[.inl ((1,13),(3,9),C8RimCover.word 1 2 3 9 10 11 12 13)]),
  ([(0,12),(4,10)],[.inl ((0,12),(4,10),C8RimCover.word 0 1 2 3 4 10 11 12)]),
]⟩
private theorem check8 : C8AdaptiveRimCover.Checked p8 cover8 31 := by
  constructor <;> decide +kernel

private def p9 : List (Fin 15) := [0,3,5,10,13]
private def cover9 : C8AdaptiveRimCover.Plan 15 := ⟨[⟨5,13,(0,2),3,true,false⟩,⟨3,10,(0,3),0,false,false⟩,⟨5,10,(0,5),0,false,false⟩,⟨3,13,(0,6),3,false,false⟩,⟨5,10,(0,10),5,true,false⟩,⟨3,13,(0,11),3,true,true⟩,⟨3,10,(0,12),3,true,false⟩,⟨5,13,(0,13),5,true,false⟩,⟨5,13,(1,3),2,true,false⟩,⟨3,13,(1,5),2,false,false⟩,⟨0,10,(1,6),1,false,true⟩,⟨5,13,(1,7),2,false,false⟩,⟨3,13,(1,10),2,true,true⟩,⟨5,10,(1,11),4,true,false⟩,⟨10,13,(1,12),2,false,false⟩,⟨3,10,(1,13),2,true,false⟩,⟨5,13,(1,14),4,true,false⟩,⟨5,13,(2,4),1,true,false⟩,⟨5,13,(2,6),1,false,false⟩,⟨0,10,(2,7),2,false,true⟩,⟨5,10,(2,8),3,true,true⟩,⟨10,13,(2,11),1,false,false⟩,⟨5,10,(2,12),3,true,false⟩,⟨0,10,(2,13),2,false,false⟩,⟨3,10,(2,14),1,true,false⟩,⟨5,13,(3,5),0,false,false⟩,⟨5,10,(3,7),2,true,true⟩,⟨3,13,(3,8),0,false,true⟩,⟨0,10,(3,12),3,false,false⟩,⟨5,10,(3,13),2,true,false⟩,⟨5,10,(4,6),1,true,true⟩,⟨5,13,(4,9),1,true,true⟩,⟨5,10,(4,14),1,true,false⟩,⟨3,10,(5,7),2,false,true⟩,⟨5,13,(5,8),0,false,true⟩,⟨3,13,(5,10),2,false,true⟩,⟨3,10,(6,8),3,false,true⟩,⟨5,13,(6,9),1,false,true⟩,⟨3,13,(6,11),3,false,true⟩,⟨10,13,(6,12),4,true,true⟩,⟨3,10,(7,9),4,false,true⟩,⟨5,13,(7,10),2,false,true⟩,⟨10,13,(7,11),3,true,true⟩,⟨3,13,(7,12),4,false,true⟩,⟨5,10,(7,13),2,false,false⟩,⟨3,10,(8,10),5,false,false⟩,⟨5,13,(8,11),3,false,true⟩,⟨5,10,(8,12),3,false,false⟩,⟨3,13,(8,13),5,false,false⟩,⟨5,10,(9,11),4,false,false⟩,⟨5,13,(9,12),4,false,true⟩,⟨5,13,(9,14),4,false,false⟩,⟨5,13,(10,13),5,false,false⟩,⟨3,10,(11,14),4,true,false⟩,⟨3,13,(12,14),4,true,true⟩],[
  ([(8,14),(5,11),(2,5)],[.inl ((8,14),(5,11),C8RimCover.word 5 6 7 8 14 13 12 11),.inl ((8,14),(2,5),C8RimCover.word 5 6 7 8 14 0 1 2),.inl ((5,11),(2,5),C8RimCover.word 11 12 13 14 0 1 2 5)]),
  ([(0,9),(3,6)],[.inl ((0,9),(3,6),C8RimCover.word 0 1 2 3 6 7 8 9)]),
  ([(4,10),(1,4)],[.inl ((4,10),(1,4),C8RimCover.word 10 11 12 13 14 0 1 4)]),
  ([(4,13),(4,7)],[.inl ((4,13),(4,7),C8RimCover.word 7 8 9 10 11 12 13 4)]),
  ([(9,13),(6,10)],[.inl ((9,13),(6,10),C8RimCover.word 6 7 8 9 13 12 11 10)]),
  ([(5,14)],[]),
  ([(3,14)],[]),
  ([(11,13)],[]),
  ([(10,14)],[]),
  ([(4,8)],[]),
  ([(5,9)],[]),
  ([(10,12)],[]),
  ([(0,4)],[]),
  ([(3,9)],[]),
]⟩
private theorem check9 : C8AdaptiveRimCover.Checked p9 cover9 31 := by
  constructor <;> decide +kernel

private def p10 : List (Fin 15) := [0,3,8,10,13]
private def cover10 : C8AdaptiveRimCover.Plan 15 := ⟨[⟨3,10,(0,3),0,false,false⟩,⟨8,13,(0,5),3,true,false⟩,⟨3,13,(0,6),3,false,false⟩,⟨3,8,(0,10),3,true,false⟩,⟨8,13,(0,11),3,false,false⟩,⟨3,10,(0,12),3,true,false⟩,⟨0,8,(0,13),0,false,false⟩,⟨0,8,(1,4),1,false,true⟩,⟨3,13,(1,5),2,false,false⟩,⟨8,13,(1,6),2,true,false⟩,⟨3,10,(1,7),2,true,true⟩,⟨8,13,(1,10),2,false,false⟩,⟨3,8,(1,11),2,true,false⟩,⟨10,13,(1,12),2,false,false⟩,⟨3,10,(1,13),2,true,false⟩,⟨0,10,(1,14),1,false,false⟩,⟨3,13,(2,4),1,false,false⟩,⟨0,8,(2,5),2,false,true⟩,⟨3,10,(2,6),1,true,true⟩,⟨8,13,(2,7),1,true,false⟩,⟨10,13,(2,11),1,false,false⟩,⟨3,8,(2,12),1,true,false⟩,⟨0,10,(2,13),2,false,false⟩,⟨3,10,(2,14),1,true,false⟩,⟨3,10,(3,5),0,false,true⟩,⟨0,8,(3,6),3,false,true⟩,⟨8,13,(3,8),0,false,false⟩,⟨0,10,(3,12),3,false,false⟩,⟨8,13,(3,13),5,true,false⟩,⟨3,10,(4,6),1,false,true⟩,⟨0,8,(4,7),4,false,true⟩,⟨8,10,(4,9),4,true,true⟩,⟨8,13,(4,14),4,true,false⟩,⟨3,10,(5,7),2,false,true⟩,⟨0,8,(5,8),5,false,false⟩,⟨3,13,(5,10),2,false,true⟩,⟨8,13,(5,11),3,true,true⟩,⟨3,10,(6,8),3,false,true⟩,⟨8,13,(6,10),2,true,true⟩,⟨3,13,(6,11),3,false,true⟩,⟨10,13,(6,12),4,true,true⟩,⟨8,13,(7,9),1,true,true⟩,⟨10,13,(7,11),3,true,true⟩,⟨3,13,(7,12),4,false,true⟩,⟨0,10,(7,13),2,true,true⟩,⟨3,10,(8,10),5,false,false⟩,⟨0,10,(8,12),3,true,true⟩,⟨3,13,(8,13),5,false,false⟩,⟨0,10,(9,11),4,true,true⟩,⟨8,10,(9,14),1,false,false⟩,⟨0,8,(10,12),3,true,false⟩,⟨3,10,(10,13),5,true,false⟩,⟨0,8,(11,13),2,true,false⟩,⟨3,10,(11,14),4,true,false⟩,⟨8,13,(12,14),4,false,false⟩],[
  ([(4,10)],[]),
  ([(0,2)],[]),
  ([(3,14)],[]),
  ([(10,14)],[]),
  ([(4,8)],[]),
  ([(9,13)],[]),
  ([(5,9)],[]),
  ([(8,14)],[]),
  ([(3,9),(9,12)],[.inl ((3,9),(9,12),C8RimCover.word 12 13 14 0 1 2 3 9)]),
  ([(1,3),(2,8)],[.inl ((1,3),(2,8),C8RimCover.word 1 2 8 7 6 5 4 3)]),
  ([(0,4),(3,7)],[.inl ((0,4),(3,7),C8RimCover.word 0 1 2 3 7 6 5 4)]),
  ([(0,9),(6,9)],[.inl ((0,9),(6,9),C8RimCover.word 0 1 2 3 4 5 6 9)]),
  ([(8,11),(5,14)],[.inl ((8,11),(5,14),C8RimCover.word 5 6 7 8 11 12 13 14)]),
  ([(4,13),(7,10)],[.inl ((4,13),(7,10),C8RimCover.word 4 5 6 7 10 11 12 13)]),
]⟩
private theorem check10 : C8AdaptiveRimCover.Checked p10 cover10 31 := by
  constructor <;> decide +kernel

private def p11 : List (Fin 15) := [0,3,8,11,13]
private def cover11 : C8AdaptiveRimCover.Plan 15 := ⟨[⟨3,11,(0,2),1,true,false⟩,⟨0,8,(0,3),0,false,true⟩,⟨3,11,(0,4),1,false,false⟩,⟨8,13,(0,5),3,true,false⟩,⟨3,13,(0,6),3,false,false⟩,⟨8,11,(0,9),1,false,false⟩,⟨3,8,(0,10),3,true,false⟩,⟨8,13,(0,11),3,false,false⟩,⟨3,11,(0,13),3,true,false⟩,⟨3,11,(1,3),0,false,false⟩,⟨0,8,(1,4),1,false,true⟩,⟨3,13,(1,5),2,false,false⟩,⟨8,13,(1,6),2,true,false⟩,⟨0,11,(1,7),1,false,true⟩,⟨8,13,(1,10),2,false,false⟩,⟨3,8,(1,11),2,true,false⟩,⟨0,8,(1,12),1,false,false⟩,⟨3,11,(1,14),2,true,false⟩,⟨3,13,(2,4),1,false,false⟩,⟨0,8,(2,5),2,false,true⟩,⟨0,3,(2,6),2,false,false⟩,⟨8,13,(2,7),1,true,false⟩,⟨0,11,(2,8),2,false,true⟩,⟨0,8,(2,11),2,false,false⟩,⟨11,13,(2,12),1,false,false⟩,⟨0,11,(2,14),2,false,false⟩,⟨3,11,(3,6),0,false,true⟩,⟨8,13,(3,8),0,false,false⟩,⟨0,11,(3,9),3,false,true⟩,⟨8,13,(3,13),5,true,false⟩,⟨3,11,(4,7),1,false,true⟩,⟨3,13,(4,9),1,false,true⟩,⟨8,11,(4,10),4,true,true⟩,⟨8,13,(4,14),4,true,false⟩,⟨3,11,(5,8),2,false,true⟩,⟨8,11,(5,9),3,true,true⟩,⟨3,13,(5,10),2,false,true⟩,⟨8,13,(5,11),3,true,true⟩,⟨3,11,(5,14),2,false,false⟩,⟨3,11,(6,9),3,false,true⟩,⟨8,13,(6,10),2,true,true⟩,⟨3,13,(6,11),3,false,true⟩,⟨0,8,(6,12),3,true,true⟩,⟨8,13,(7,9),1,true,true⟩,⟨3,11,(7,10),4,false,true⟩,⟨0,8,(7,11),4,true,true⟩,⟨11,13,(7,12),4,true,true⟩,⟨0,8,(8,10),5,true,false⟩,⟨3,11,(8,11),5,false,false⟩,⟨3,13,(8,13),5,false,false⟩,⟨0,8,(9,11),4,true,false⟩,⟨0,11,(9,12),3,true,true⟩,⟨3,8,(9,14),4,true,false⟩,⟨0,8,(10,12),3,true,false⟩,⟨8,11,(10,14),2,false,false⟩,⟨3,11,(11,13),5,true,false⟩,⟨8,13,(12,14),4,false,false⟩],[
  ([(4,13),(3,5)],[.inl ((4,13),(3,5),C8RimCover.word 4 5 3 2 1 0 14 13)]),
  ([(7,13),(1,13)],[.inl ((7,13),(1,13),C8RimCover.word 1 2 3 4 5 6 7 13)]),
  ([(6,8)],[]),
  ([(3,14)],[]),
  ([(4,6)],[]),
  ([(8,12)],[]),
  ([(5,7)],[]),
  ([(8,14)],[]),
  ([(11,14)],[]),
  ([(10,13)],[]),
  ([(0,12)],[]),
  ([(9,13)],[]),
  ([(3,12)],[]),
  ([(4,8)],[]),
  ([(2,13)],[]),
  ([(3,7)],[]),
]⟩
private theorem check11 : C8AdaptiveRimCover.Checked p11 cover11 31 := by
  constructor <;> decide +kernel

private def p12 : List (Fin 15) := [0,5,7,10,12]
private def cover12 : C8AdaptiveRimCover.Plan 15 := ⟨[⟨0,7,(0,2),0,false,true⟩,⟨5,12,(0,3),2,true,false⟩,⟨7,12,(0,5),2,true,false⟩,⟨7,12,(0,9),2,false,false⟩,⟨5,10,(0,10),5,true,false⟩,⟨5,12,(0,12),5,true,false⟩,⟨0,7,(1,3),1,false,true⟩,⟨5,12,(1,4),1,true,false⟩,⟨7,12,(1,6),1,true,false⟩,⟨10,12,(1,11),1,false,false⟩,⟨5,12,(1,13),4,true,false⟩,⟨0,10,(1,14),1,false,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨5,12,(2,5),0,false,false⟩,⟨7,12,(2,7),0,false,false⟩,⟨5,10,(2,8),3,true,true⟩,⟨7,12,(2,12),5,true,false⟩,⟨0,10,(2,13),2,false,false⟩,⟨5,12,(2,14),3,true,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨5,10,(3,7),2,true,true⟩,⟨0,10,(3,8),3,false,true⟩,⟨7,10,(3,9),4,true,true⟩,⟨0,10,(3,12),3,false,false⟩,⟨7,12,(3,13),4,true,false⟩,⟨0,12,(3,14),3,false,false⟩,⟨5,10,(4,6),1,true,true⟩,⟨7,10,(4,8),3,true,true⟩,⟨0,10,(4,9),4,false,true⟩,⟨7,12,(4,10),3,true,true⟩,⟨0,12,(4,13),4,false,false⟩,⟨7,12,(4,14),3,true,false⟩,⟨5,12,(5,7),0,false,true⟩,⟨7,12,(5,9),2,true,true⟩,⟨0,10,(5,10),5,false,false⟩,⟨7,12,(6,8),1,true,true⟩,⟨10,12,(6,11),4,true,true⟩,⟨5,12,(7,9),2,false,true⟩,⟨0,7,(7,10),5,true,false⟩,⟨0,5,(7,12),3,true,false⟩,⟨5,10,(7,13),2,false,false⟩,⟨5,12,(8,10),3,false,true⟩,⟨0,7,(8,11),4,true,false⟩,⟨5,10,(8,12),3,false,false⟩,⟨0,5,(8,13),2,true,false⟩,⟨7,10,(8,14),1,false,false⟩,⟨5,12,(9,11),4,false,true⟩,⟨0,7,(9,12),3,true,false⟩,⟨7,10,(9,13),2,false,false⟩,⟨0,5,(9,14),1,true,false⟩,⟨5,12,(10,12),5,false,false⟩,⟨0,7,(10,13),2,true,false⟩,⟨7,12,(10,14),3,false,false⟩,⟨7,12,(11,13),4,false,false⟩,⟨0,7,(11,14),1,true,false⟩],[
  ([(0,11)],[]),
  ([(6,10)],[]),
  ([(7,11)],[]),
  ([(1,7)],[]),
  ([(5,11)],[]),
  ([(1,5)],[]),
  ([(2,6)],[]),
  ([(12,14)],[]),
  ([(6,12),(3,6)],[.inl ((6,12),(3,6),C8RimCover.word 12 13 14 0 1 2 3 6)]),
  ([(0,13),(5,14)],[.inl ((0,13),(5,14),C8RimCover.word 0 1 2 3 4 5 14 13)]),
  ([(1,12),(0,4)],[.inl ((1,12),(0,4),C8RimCover.word 1 2 3 4 0 14 13 12)]),
  ([(0,6),(6,9)],[.inl ((0,6),(6,9),C8RimCover.word 9 10 11 12 13 14 0 6)]),
  ([(2,11),(5,8)],[.inl ((2,11),(5,8),C8RimCover.word 2 3 4 5 8 9 10 11)]),
  ([(4,7),(1,10)],[.inl ((4,7),(1,10),C8RimCover.word 1 2 3 4 7 8 9 10)]),
]⟩
private theorem check12 : C8AdaptiveRimCover.Checked p12 cover12 31 := by
  constructor <;> decide +kernel

private def p13 : List (Fin 15) := [0,5,8,10,12]
private def cover13 : C8AdaptiveRimCover.Plan 15 := ⟨[⟨5,12,(0,3),2,true,false⟩,⟨5,10,(0,5),0,false,false⟩,⟨8,12,(0,6),2,true,false⟩,⟨8,12,(0,10),2,false,false⟩,⟨5,12,(0,12),5,true,false⟩,⟨0,8,(0,13),0,false,false⟩,⟨5,12,(1,4),1,true,false⟩,⟨5,12,(1,6),1,false,false⟩,⟨8,12,(1,7),1,true,false⟩,⟨10,12,(1,11),1,false,false⟩,⟨0,8,(1,12),1,false,false⟩,⟨5,12,(1,13),4,true,false⟩,⟨0,10,(1,14),1,false,false⟩,⟨5,12,(2,5),0,false,false⟩,⟨5,8,(2,6),3,true,true⟩,⟨0,10,(2,7),2,false,true⟩,⟨8,12,(2,8),0,false,false⟩,⟨0,8,(2,11),2,false,false⟩,⟨5,10,(2,12),3,true,false⟩,⟨0,10,(2,13),2,false,false⟩,⟨5,12,(2,14),3,true,false⟩,⟨0,8,(3,6),3,false,true⟩,⟨5,10,(3,7),2,true,true⟩,⟨0,10,(3,8),3,false,true⟩,⟨5,12,(3,9),2,true,true⟩,⟨8,12,(3,12),5,true,false⟩,⟨5,10,(3,13),2,true,false⟩,⟨0,12,(3,14),3,false,false⟩,⟨5,10,(4,6),1,true,true⟩,⟨0,8,(4,7),4,false,true⟩,⟨5,12,(4,8),1,true,true⟩,⟨8,10,(4,9),4,true,true⟩,⟨8,12,(4,13),4,true,false⟩,⟨5,10,(4,14),1,true,false⟩,⟨5,12,(5,7),0,false,true⟩,⟨0,8,(5,8),5,false,false⟩,⟨8,12,(5,10),3,true,true⟩,⟨8,12,(5,14),3,true,false⟩,⟨5,12,(6,8),1,false,true⟩,⟨8,12,(6,9),2,true,true⟩,⟨10,12,(6,11),4,true,true⟩,⟨5,8,(6,12),1,false,false⟩,⟨5,12,(7,9),2,false,true⟩,⟨5,8,(7,11),2,false,false⟩,⟨0,5,(7,12),3,true,false⟩,⟨5,10,(7,13),2,false,false⟩,⟨5,12,(8,10),3,false,true⟩,⟨5,10,(8,12),3,false,false⟩,⟨0,5,(8,13),2,true,false⟩,⟨5,12,(8,14),3,false,false⟩,⟨5,12,(9,11),4,false,true⟩,⟨5,12,(9,13),4,false,false⟩,⟨8,10,(9,14),1,false,false⟩,⟨5,12,(10,12),5,false,false⟩,⟨0,8,(11,13),2,true,false⟩,⟨8,12,(11,14),3,false,false⟩,⟨0,8,(12,14),1,true,false⟩],[
  ([(1,10),(0,2)],[.inl ((1,10),(0,2),C8RimCover.word 1 2 0 14 13 12 11 10)]),
  ([(4,10),(3,5)],[.inl ((4,10),(3,5),C8RimCover.word 3 4 10 9 8 7 6 5)]),
  ([(7,10)],[]),
  ([(2,4)],[]),
  ([(5,9)],[]),
  ([(8,11)],[]),
  ([(6,10)],[]),
  ([(0,4)],[]),
  ([(0,11)],[]),
  ([(0,9)],[]),
  ([(10,13)],[]),
  ([(9,12)],[]),
  ([(1,5)],[]),
  ([(5,11)],[]),
  ([(10,14)],[]),
  ([(1,3)],[]),
]⟩
private theorem check13 : C8AdaptiveRimCover.Checked p13 cover13 31 := by
  constructor <;> decide +kernel

private def p14 : List (Fin 15) := [0,5,8,10,13]
private def cover14 : C8AdaptiveRimCover.Plan 15 := ⟨[⟨5,13,(0,2),3,true,false⟩,⟨0,8,(0,3),0,false,true⟩,⟨8,13,(0,5),3,true,false⟩,⟨5,10,(0,10),5,true,false⟩,⟨8,13,(0,11),3,false,false⟩,⟨5,13,(0,13),5,true,false⟩,⟨5,13,(1,3),2,true,false⟩,⟨0,8,(1,4),1,false,true⟩,⟨8,13,(1,6),2,true,false⟩,⟨5,13,(1,7),2,false,false⟩,⟨8,13,(1,10),2,false,false⟩,⟨5,10,(1,11),4,true,false⟩,⟨10,13,(1,12),2,false,false⟩,⟨5,13,(1,14),4,true,false⟩,⟨5,13,(2,4),1,true,false⟩,⟨0,8,(2,5),2,false,true⟩,⟨5,13,(2,6),1,false,false⟩,⟨8,13,(2,7),1,true,false⟩,⟨5,10,(2,8),3,true,true⟩,⟨10,13,(2,11),1,false,false⟩,⟨5,10,(2,12),3,true,false⟩,⟨0,10,(2,13),2,false,false⟩,⟨5,13,(3,5),0,false,false⟩,⟨0,8,(3,6),3,false,true⟩,⟨5,10,(3,7),2,true,true⟩,⟨8,13,(3,8),0,false,false⟩,⟨0,10,(3,12),3,false,false⟩,⟨8,13,(3,13),5,true,false⟩,⟨5,10,(4,6),1,true,true⟩,⟨0,8,(4,7),4,false,true⟩,⟨8,10,(4,9),4,true,true⟩,⟨8,13,(4,14),4,true,false⟩,⟨5,13,(5,8),0,false,true⟩,⟨0,10,(5,10),5,false,false⟩,⟨8,13,(5,11),3,true,true⟩,⟨5,13,(6,9),1,false,true⟩,⟨8,13,(6,10),2,true,true⟩,⟨0,5,(6,11),4,true,false⟩,⟨10,13,(6,12),4,true,true⟩,⟨8,13,(7,9),1,true,true⟩,⟨5,13,(7,10),2,false,true⟩,⟨10,13,(7,11),3,true,true⟩,⟨0,5,(7,12),3,true,false⟩,⟨5,10,(7,13),2,false,false⟩,⟨0,8,(8,10),5,true,false⟩,⟨5,13,(8,11),3,false,true⟩,⟨5,10,(8,12),3,false,false⟩,⟨0,5,(8,13),2,true,false⟩,⟨5,10,(9,11),4,false,false⟩,⟨5,13,(9,12),4,false,true⟩,⟨8,10,(9,14),1,false,false⟩,⟨0,8,(10,12),3,true,false⟩,⟨5,13,(10,13),5,false,false⟩,⟨0,8,(11,13),2,true,false⟩,⟨8,13,(12,14),4,false,false⟩],[
  ([(9,13)],[]),
  ([(10,14)],[]),
  ([(6,8)],[]),
  ([(5,9)],[]),
  ([(4,13)],[]),
  ([(3,14)],[]),
  ([(0,9)],[]),
  ([(0,4)],[]),
  ([(8,14),(2,14)],[.inl ((8,14),(2,14),C8RimCover.word 2 3 4 5 6 7 8 14)]),
  ([(5,7),(0,6)],[.inl ((5,7),(0,6),C8RimCover.word 0 1 2 3 4 5 7 6)]),
  ([(4,8),(1,5)],[.inl ((4,8),(1,5),C8RimCover.word 1 2 3 4 8 7 6 5)]),
  ([(5,14),(11,14)],[.inl ((5,14),(11,14),C8RimCover.word 5 6 7 8 9 10 11 14)]),
  ([(1,13),(3,9)],[.inl ((1,13),(3,9),C8RimCover.word 1 2 3 9 10 11 12 13)]),
  ([(4,10),(0,12)],[.inl ((4,10),(0,12),C8RimCover.word 0 1 2 3 4 10 11 12)]),
]⟩
private theorem check14 : C8AdaptiveRimCover.Checked p14 cover14 31 := by
  constructor <;> decide +kernel

private def cells : List (Cell sharedRows15 31) := [
  .unique ⟨p0,cover0,check0⟩,
  .unique ⟨p1,cover1,check1⟩,
  .unique ⟨p2,cover2,check2⟩,
  .unique ⟨p3,cover3,check3⟩,
  .unique ⟨p4,cover4,check4⟩,
  .unique ⟨p5,cover5,check5⟩,
  .unique ⟨p6,cover6,check6⟩,
  .unique ⟨p7,cover7,check7⟩,
  .unique ⟨p8,cover8,check8⟩,
  .unique ⟨p9,cover9,check9⟩,
  .unique ⟨p10,cover10,check10⟩,
  .unique ⟨p11,cover11,check11⟩,
  .unique ⟨p12,cover12,check12⟩,
  .unique ⟨p13,cover13,check13⟩,
  .unique ⟨p14,cover14,check14⟩,
]
private theorem allProfiles : C8FastRimProfiles.normalized 15 5=cells.map profile := by decide +kernel

theorem bound15At5 {n : Nat} (G : Graph n) (f : Fin 15 → Fin n) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast 16) (avoid : ¬ContainsExact G 8) (x : Fin n)
    (away : ∀ i,x≠f i) (hits : 5≤G.neighbourCountOn f x) : (G.induced f).edgeCount≤31 :=
  actual G f (by decide) once rim longest avoid x away (by decide) hits
    sharedRows15 sharedCheck15 cells (allProfiles ▸ List.Subset.refl _)

#print axioms bound15At5
end Erdos556External.C8MixedRimCover
