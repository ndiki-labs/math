module
import all C8MixedRimCover
import all C8SharedRim16

/-! Christian Hissibini, private. Checked attachment certificate schedule. -/
namespace Erdos556External.C8MixedRimCover
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def p0 : List (Fin 16) := [0,2,4,7,9]
private def cover0 : C8AdaptiveRimCover.Plan 16 := ⟨[⟨0,7,(0,2),0,false,true⟩,⟨2,7,(0,4),2,true,true⟩,⟨4,7,(0,6),4,true,true⟩,⟨4,9,(0,8),4,true,true⟩,⟨4,9,(0,10),4,true,false⟩,⟨2,9,(0,12),2,true,false⟩,⟨0,9,(0,14),0,false,false⟩,⟨2,7,(1,3),1,true,true⟩,⟨4,7,(1,5),3,true,true⟩,⟨0,2,(1,6),1,false,false⟩,⟨4,9,(1,7),3,true,true⟩,⟨4,7,(1,9),3,true,false⟩,⟨4,9,(1,11),3,true,false⟩,⟨0,2,(1,12),4,true,true⟩,⟨2,9,(1,13),1,true,false⟩,⟨0,4,(1,14),2,true,true⟩,⟨2,9,(2,4),0,false,true⟩,⟨4,9,(2,6),2,true,true⟩,⟨0,4,(2,7),2,false,false⟩,⟨4,7,(2,10),2,true,false⟩,⟨4,9,(2,12),2,true,false⟩,⟨0,4,(2,13),3,true,true⟩,⟨2,9,(2,14),0,false,false⟩,⟨4,9,(3,5),1,true,true⟩,⟨0,4,(3,6),3,false,false⟩,⟨0,9,(3,7),3,false,true⟩,⟨7,9,(3,8),4,true,true⟩,⟨0,7,(3,9),3,false,false⟩,⟨4,7,(3,11),1,true,false⟩,⟨4,9,(3,13),1,true,false⟩,⟨2,4,(3,14),4,true,true⟩,⟨0,7,(3,15),1,true,true⟩,⟨2,9,(4,6),2,false,true⟩,⟨0,9,(4,8),4,false,true⟩,⟨2,7,(4,10),2,false,false⟩,⟨4,7,(4,12),0,false,false⟩,⟨4,9,(4,14),0,false,false⟩,⟨2,9,(5,7),3,false,true⟩,⟨2,7,(5,9),3,false,false⟩,⟨4,7,(5,11),1,false,false⟩,⟨4,9,(5,13),1,false,false⟩,⟨2,7,(5,15),3,true,true⟩,⟨2,9,(6,8),4,false,true⟩,⟨4,7,(6,10),2,false,false⟩,⟨4,9,(6,12),2,false,false⟩,⟨2,7,(6,14),4,true,true⟩,⟨2,9,(7,9),5,false,false⟩,⟨4,9,(7,11),3,false,false⟩,⟨2,7,(7,13),5,true,false⟩,⟨4,7,(7,15),5,true,false⟩,⟨4,9,(8,10),4,false,false⟩,⟨0,9,(8,12),4,true,true⟩,⟨7,9,(8,13),1,false,false⟩,⟨2,9,(8,14),4,true,true⟩,⟨0,9,(9,11),5,true,false⟩,⟨2,9,(9,13),5,true,false⟩,⟨4,9,(9,15),5,true,false⟩,⟨0,9,(10,12),4,true,false⟩,⟨2,9,(10,14),4,true,false⟩,⟨0,9,(11,13),3,true,false⟩,⟨2,9,(11,15),3,true,false⟩,⟨0,9,(12,14),2,true,false⟩,⟨0,9,(13,15),1,true,false⟩],[
  ([(6,9)],[]),
  ([(1,15)],[]),
  ([(1,4)],[]),
  ([(12,15)],[]),
  ([(0,3)],[]),
  ([(2,8)],[]),
  ([(5,8),(7,12)],[.inl ((5,8),(7,12),C8RimCover.word 5 6 7 12 11 10 9 8)]),
  ([(11,14)],[]),
  ([(10,13),(6,11)],[.inl ((10,13),(6,11),C8RimCover.word 6 7 8 9 10 13 12 11)]),
  ([(7,10),(9,14)],[.inl ((7,10),(9,14),C8RimCover.word 7 8 9 14 13 12 11 10)]),
  ([(2,15),(0,11)],[.inl ((2,15),(0,11),C8RimCover.word 0 1 2 15 14 13 12 11)]),
  ([(9,12),(5,10)],[.inl ((9,12),(5,10),C8RimCover.word 5 6 7 8 9 12 11 10)]),
  ([(0,13),(4,15)],[.inl ((0,13),(4,15),C8RimCover.word 0 1 2 3 4 15 14 13)]),
  ([(4,7),(0,5)],[.inl ((4,7),(0,5),C8RimCover.word 0 1 2 3 4 7 6 5)]),
  ([(2,5),(4,9)],[.inl ((2,5),(4,9),C8RimCover.word 2 3 4 9 8 7 6 5)]),
  ([(10,15),(8,11)],[.inl ((10,15),(8,11),C8RimCover.word 8 9 10 15 14 13 12 11)]),
]⟩
private theorem check0 : C8AdaptiveRimCover.Checked p0 cover0 32 := by
  constructor <;> decide +kernel

private def p2 : List (Fin 16) := [0,2,4,9,11]
private def cover2 : C8AdaptiveRimCover.Plan 16 := ⟨[⟨2,11,(0,2),0,false,false⟩,⟨4,11,(0,4),0,false,false⟩,⟨2,9,(0,6),2,true,true⟩,⟨4,9,(0,8),4,true,true⟩,⟨4,11,(0,10),4,true,true⟩,⟨4,11,(0,12),4,true,false⟩,⟨2,11,(0,14),2,true,false⟩,⟨2,9,(1,5),1,true,true⟩,⟨0,2,(1,6),1,false,false⟩,⟨4,9,(1,7),3,true,true⟩,⟨4,11,(1,9),3,true,true⟩,⟨4,9,(1,11),3,true,false⟩,⟨0,2,(1,12),4,true,true⟩,⟨4,11,(1,13),3,true,false⟩,⟨0,4,(1,14),2,true,true⟩,⟨2,11,(1,15),1,true,false⟩,⟨2,9,(2,4),0,false,true⟩,⟨4,9,(2,6),2,true,true⟩,⟨0,4,(2,7),2,false,false⟩,⟨4,11,(2,8),2,true,true⟩,⟨4,9,(2,12),2,true,false⟩,⟨0,4,(2,13),3,true,true⟩,⟨4,11,(2,14),2,true,false⟩,⟨4,9,(3,5),1,true,true⟩,⟨0,4,(3,6),3,false,false⟩,⟨4,11,(3,7),1,true,true⟩,⟨2,4,(3,8),1,false,false⟩,⟨0,11,(3,9),3,false,true⟩,⟨0,9,(3,11),3,false,false⟩,⟨4,9,(3,13),1,true,false⟩,⟨2,4,(3,14),4,true,true⟩,⟨4,11,(3,15),1,true,false⟩,⟨4,11,(4,6),0,false,true⟩,⟨2,11,(4,8),2,false,true⟩,⟨0,11,(4,10),4,false,true⟩,⟨2,9,(4,12),2,false,false⟩,⟨4,9,(4,14),0,false,false⟩,⟨4,11,(5,7),1,false,true⟩,⟨2,11,(5,9),3,false,true⟩,⟨9,11,(5,10),4,true,true⟩,⟨2,9,(5,11),3,false,false⟩,⟨4,9,(5,13),1,false,false⟩,⟨4,11,(5,15),1,false,false⟩,⟨4,11,(6,8),2,false,true⟩,⟨2,11,(6,10),4,false,true⟩,⟨4,9,(6,12),2,false,false⟩,⟨4,11,(6,14),2,false,false⟩,⟨4,11,(7,9),3,false,true⟩,⟨4,9,(7,11),3,false,false⟩,⟨4,11,(7,13),3,false,false⟩,⟨2,9,(7,15),3,true,true⟩,⟨4,11,(8,10),4,false,true⟩,⟨4,11,(8,12),4,false,false⟩,⟨2,9,(8,14),4,true,true⟩,⟨4,11,(9,11),5,false,false⟩,⟨2,9,(9,13),5,true,false⟩,⟨4,9,(9,15),5,true,false⟩,⟨0,11,(10,12),4,true,true⟩,⟨2,11,(10,14),4,true,true⟩,⟨9,11,(10,15),1,false,false⟩,⟨2,11,(11,13),5,true,false⟩,⟨4,11,(11,15),5,true,false⟩,⟨2,11,(12,14),4,true,false⟩,⟨2,11,(13,15),3,true,false⟩],[
  ([(1,4)],[]),
  ([(1,3)],[]),
  ([(0,3)],[]),
  ([(2,10)],[]),
  ([(11,14),(7,12)],[.inl ((11,14),(7,12),C8RimCover.word 7 8 9 10 11 14 13 12)]),
  ([(5,8)],[]),
  ([(12,15),(8,13)],[.inl ((12,15),(8,13),C8RimCover.word 8 9 10 11 12 15 14 13)]),
  ([(6,9)],[]),
  ([(2,5),(4,9)],[.inl ((2,5),(4,9),C8RimCover.word 2 3 4 9 8 7 6 5)]),
  ([(8,11)],[]),
  ([(10,13),(6,11)],[.inl ((10,13),(6,11),C8RimCover.word 6 7 8 9 10 13 12 11)]),
  ([(7,10),(9,14)],[.inl ((7,10),(9,14),C8RimCover.word 7 8 9 14 13 12 11 10)]),
  ([(2,15),(0,11)],[.inl ((2,15),(0,11),C8RimCover.word 0 1 2 15 14 13 12 11)]),
  ([(9,12)],[]),
  ([(4,15),(0,13)],[.inl ((4,15),(0,13),C8RimCover.word 0 1 2 3 4 15 14 13)]),
  ([(0,5),(4,7)],[.inl ((0,5),(4,7),C8RimCover.word 0 1 2 3 4 7 6 5)]),
]⟩
private theorem check2 : C8AdaptiveRimCover.Checked p2 cover2 32 := by
  constructor <;> decide +kernel

private def p4 : List (Fin 16) := [0,2,4,11,13]
private def cover4 : C8AdaptiveRimCover.Plan 16 := ⟨[⟨4,13,(0,2),2,true,false⟩,⟨4,11,(0,4),0,false,false⟩,⟨4,13,(0,6),2,false,false⟩,⟨2,11,(0,8),2,true,true⟩,⟨4,11,(0,10),4,true,true⟩,⟨4,13,(0,12),4,true,true⟩,⟨4,13,(0,14),4,true,false⟩,⟨4,13,(1,3),1,true,false⟩,⟨4,13,(1,5),1,false,false⟩,⟨0,2,(1,6),1,false,false⟩,⟨2,11,(1,7),1,true,true⟩,⟨4,11,(1,9),3,true,true⟩,⟨4,13,(1,11),3,true,true⟩,⟨11,13,(1,12),1,false,false⟩,⟨4,11,(1,13),3,true,false⟩,⟨0,4,(1,14),2,true,true⟩,⟨4,13,(1,15),3,true,false⟩,⟨4,13,(2,4),0,false,false⟩,⟨2,11,(2,6),0,false,true⟩,⟨0,4,(2,7),2,false,false⟩,⟨4,11,(2,8),2,true,true⟩,⟨4,13,(2,10),2,true,true⟩,⟨0,4,(2,13),3,true,true⟩,⟨4,11,(2,14),2,true,false⟩,⟨0,4,(3,6),3,false,false⟩,⟨4,11,(3,7),1,true,true⟩,⟨2,4,(3,8),1,false,false⟩,⟨4,13,(3,9),1,true,true⟩,⟨0,13,(3,11),3,false,true⟩,⟨0,11,(3,13),3,false,false⟩,⟨2,4,(3,14),4,true,true⟩,⟨4,11,(3,15),1,true,false⟩,⟨4,11,(4,6),0,false,true⟩,⟨4,13,(4,8),0,false,true⟩,⟨2,13,(4,10),2,false,true⟩,⟨0,13,(4,12),4,false,true⟩,⟨2,11,(4,14),2,false,false⟩,⟨4,11,(5,7),1,false,true⟩,⟨4,13,(5,9),1,false,true⟩,⟨2,13,(5,11),3,false,true⟩,⟨2,11,(5,13),3,false,false⟩,⟨4,11,(5,15),1,false,false⟩,⟨4,11,(6,8),2,false,true⟩,⟨4,13,(6,10),2,false,true⟩,⟨2,13,(6,12),4,false,true⟩,⟨4,11,(6,14),2,false,false⟩,⟨4,11,(7,9),3,false,true⟩,⟨4,13,(7,11),3,false,true⟩,⟨11,13,(7,12),4,true,true⟩,⟨4,11,(7,13),3,false,false⟩,⟨4,13,(7,15),3,false,false⟩,⟨4,11,(8,10),4,false,true⟩,⟨4,13,(8,12),4,false,true⟩,⟨4,13,(8,14),4,false,false⟩,⟨4,11,(9,11),5,false,false⟩,⟨4,13,(9,13),5,false,false⟩,⟨2,11,(9,15),3,true,true⟩,⟨0,11,(10,12),4,true,true⟩,⟨2,11,(10,14),4,true,true⟩,⟨2,11,(11,13),5,true,false⟩,⟨4,11,(11,15),5,true,false⟩,⟨2,13,(12,14),4,true,true⟩,⟨4,13,(13,15),5,true,false⟩],[
  ([(2,12)],[]),
  ([(5,8)],[]),
  ([(11,14)],[]),
  ([(1,4)],[]),
  ([(0,3)],[]),
  ([(3,5)],[]),
  ([(2,15),(0,11)],[.inl ((2,15),(0,11),C8RimCover.word 0 1 2 15 14 13 12 11)]),
  ([(12,15),(8,13)],[.inl ((12,15),(8,13),C8RimCover.word 8 9 10 11 12 15 14 13)]),
  ([(6,9)],[]),
  ([(7,10),(9,14)],[.inl ((7,10),(9,14),C8RimCover.word 7 8 9 14 13 12 11 10)]),
  ([(9,12),(5,10)],[.inl ((9,12),(5,10),C8RimCover.word 5 6 7 8 9 12 11 10)]),
  ([(10,13),(6,11)],[.inl ((10,13),(6,11),C8RimCover.word 6 7 8 9 10 13 12 11)]),
  ([(4,7),(0,5)],[.inl ((4,7),(0,5),C8RimCover.word 0 1 2 3 4 7 6 5)]),
  ([(0,13),(4,15)],[.inl ((0,13),(4,15),C8RimCover.word 0 1 2 3 4 15 14 13)]),
  ([(2,5),(4,9)],[.inl ((2,5),(4,9),C8RimCover.word 2 3 4 9 8 7 6 5)]),
  ([(10,15),(8,11)],[.inl ((10,15),(8,11),C8RimCover.word 8 9 10 15 14 13 12 11)]),
]⟩
private theorem check4 : C8AdaptiveRimCover.Checked p4 cover4 32 := by
  constructor <;> decide +kernel

private def p5 : List (Fin 16) := [0,2,5,7,9]
private def cover5 : C8AdaptiveRimCover.Plan 16 := ⟨[⟨0,7,(0,2),0,false,true⟩,⟨2,7,(0,4),2,true,true⟩,⟨2,9,(0,6),2,true,true⟩,⟨2,5,(0,8),2,true,false⟩,⟨2,7,(0,10),2,true,false⟩,⟨2,9,(0,12),2,true,false⟩,⟨0,9,(0,14),0,false,false⟩,⟨2,7,(1,3),1,true,true⟩,⟨2,9,(1,5),1,true,true⟩,⟨5,7,(1,6),4,true,true⟩,⟨2,5,(1,9),1,true,false⟩,⟨2,7,(1,11),1,true,false⟩,⟨0,2,(1,12),4,true,true⟩,⟨2,9,(1,13),1,true,false⟩,⟨0,5,(1,15),1,true,true⟩,⟨2,9,(2,4),0,false,true⟩,⟨0,9,(2,6),2,false,true⟩,⟨5,9,(2,7),3,true,true⟩,⟨0,5,(2,8),2,false,false⟩,⟨2,5,(2,10),0,false,false⟩,⟨2,7,(2,12),0,false,false⟩,⟨2,9,(2,14),0,false,false⟩,⟨2,9,(3,5),1,false,true⟩,⟨5,9,(3,6),2,true,true⟩,⟨0,9,(3,7),3,false,true⟩,⟨7,9,(3,8),4,true,true⟩,⟨2,5,(3,9),1,false,false⟩,⟨2,7,(3,11),1,false,false⟩,⟨2,9,(3,13),1,false,false⟩,⟨2,5,(3,15),3,true,true⟩,⟨2,9,(4,6),2,false,true⟩,⟨2,5,(4,8),2,false,false⟩,⟨2,7,(4,10),2,false,false⟩,⟨2,9,(4,12),2,false,false⟩,⟨2,5,(4,14),4,true,true⟩,⟨2,9,(5,7),3,false,true⟩,⟨2,7,(5,9),3,false,false⟩,⟨2,9,(5,11),3,false,false⟩,⟨2,5,(5,13),5,true,false⟩,⟨2,7,(5,15),3,true,true⟩,⟨2,9,(6,8),4,false,true⟩,⟨2,9,(6,10),4,false,false⟩,⟨5,7,(6,11),1,false,false⟩,⟨0,7,(6,12),4,true,true⟩,⟨2,7,(6,14),4,true,true⟩,⟨2,9,(7,9),5,false,false⟩,⟨0,7,(7,11),5,true,false⟩,⟨5,9,(7,12),2,false,false⟩,⟨2,7,(7,13),5,true,false⟩,⟨2,9,(7,15),3,true,true⟩,⟨5,9,(8,11),3,false,false⟩,⟨0,9,(8,12),4,true,true⟩,⟨7,9,(8,13),1,false,false⟩,⟨2,9,(8,14),4,true,true⟩,⟨0,9,(9,11),5,true,false⟩,⟨2,9,(9,13),5,true,false⟩,⟨2,7,(9,15),3,true,false⟩,⟨0,9,(10,12),4,true,false⟩,⟨2,9,(10,14),4,true,false⟩,⟨0,9,(11,13),3,true,false⟩,⟨2,9,(11,15),3,true,false⟩,⟨0,9,(12,14),2,true,false⟩,⟨0,9,(13,15),1,true,false⟩],[
  ([(8,10)],[]),
  ([(5,8)],[]),
  ([(1,7)],[]),
  ([(10,13)],[]),
  ([(6,9)],[]),
  ([(0,3)],[]),
  ([(7,10),(9,14)],[.inl ((7,10),(9,14),C8RimCover.word 7 8 9 14 13 12 11 10)]),
  ([(12,15),(3,14)],[.inl ((12,15),(3,14),C8RimCover.word 12 13 14 3 2 1 0 15)]),
  ([(11,14),(2,13)],[.inl ((11,14),(2,13),C8RimCover.word 11 12 13 2 1 0 15 14)]),
  ([(1,4)],[]),
  ([(2,15),(0,11)],[.inl ((2,15),(0,11),C8RimCover.word 0 1 2 15 14 13 12 11)]),
  ([(2,5),(4,9)],[.inl ((2,5),(4,9),C8RimCover.word 2 3 4 9 8 7 6 5)]),
  ([(0,13),(4,15)],[.inl ((0,13),(4,15),C8RimCover.word 0 1 2 3 4 15 14 13)]),
  ([(4,7),(0,5)],[.inl ((4,7),(0,5),C8RimCover.word 0 1 2 3 4 7 6 5)]),
  ([(9,12),(5,10)],[.inl ((9,12),(5,10),C8RimCover.word 5 6 7 8 9 12 11 10)]),
  ([(10,15),(1,14)],[.inl ((10,15),(1,14),C8RimCover.word 10 11 12 13 14 1 0 15)]),
]⟩
private theorem check5 : C8AdaptiveRimCover.Checked p5 cover5 32 := by
  constructor <;> decide +kernel

private def p6 : List (Fin 16) := [0,2,5,7,14]
private def cover6 : C8AdaptiveRimCover.Plan 16 := ⟨[⟨5,14,(0,2),3,true,false⟩,⟨7,14,(0,4),3,true,false⟩,⟨2,14,(0,5),3,false,false⟩,⟨5,14,(0,8),3,false,false⟩,⟨7,14,(0,10),3,false,false⟩,⟨2,14,(0,11),2,true,true⟩,⟨0,7,(0,12),0,false,false⟩,⟨5,14,(0,14),5,true,false⟩,⟨5,14,(1,3),2,true,false⟩,⟨2,14,(1,4),2,false,false⟩,⟨7,14,(1,5),2,true,false⟩,⟨5,7,(1,6),4,true,true⟩,⟨5,14,(1,7),2,false,false⟩,⟨7,14,(1,9),2,false,false⟩,⟨2,7,(1,11),1,true,false⟩,⟨0,2,(1,12),4,true,true⟩,⟨5,14,(1,13),4,true,true⟩,⟨5,14,(1,15),4,true,false⟩,⟨5,14,(2,4),1,true,false⟩,⟨7,14,(2,6),1,true,false⟩,⟨7,14,(2,8),1,false,false⟩,⟨2,5,(2,10),0,false,false⟩,⟨5,14,(2,12),3,true,true⟩,⟨7,14,(2,14),5,true,false⟩,⟨5,14,(3,5),0,false,false⟩,⟨7,14,(3,7),0,false,false⟩,⟨2,5,(3,9),1,false,false⟩,⟨5,14,(3,11),2,true,true⟩,⟨7,14,(3,13),4,true,true⟩,⟨7,14,(3,15),4,true,false⟩,⟨0,7,(4,6),4,false,true⟩,⟨2,5,(4,8),2,false,false⟩,⟨5,14,(4,10),1,true,true⟩,⟨7,14,(4,12),3,true,true⟩,⟨2,5,(4,14),4,true,true⟩,⟨0,14,(4,15),4,false,false⟩,⟨0,7,(5,7),5,false,false⟩,⟨5,14,(5,9),0,false,true⟩,⟨7,14,(5,11),2,true,true⟩,⟨2,5,(5,13),5,true,false⟩,⟨2,7,(5,15),3,true,true⟩,⟨2,7,(6,8),4,false,false⟩,⟨7,14,(6,10),1,true,true⟩,⟨5,7,(6,11),1,false,false⟩,⟨0,7,(6,12),4,true,true⟩,⟨2,7,(6,14),4,true,true⟩,⟨7,14,(7,9),0,false,true⟩,⟨5,14,(7,11),2,false,true⟩,⟨2,7,(7,13),5,true,false⟩,⟨2,5,(7,15),3,true,false⟩,⟨7,14,(8,10),1,false,true⟩,⟨5,14,(8,12),3,false,true⟩,⟨2,7,(8,14),4,true,false⟩,⟨7,14,(9,11),2,false,true⟩,⟨5,14,(9,13),4,false,true⟩,⟨5,14,(9,15),4,false,false⟩,⟨7,14,(10,12),3,false,true⟩,⟨5,14,(10,14),5,false,false⟩,⟨0,14,(10,15),1,true,true⟩,⟨7,14,(11,13),4,false,true⟩,⟨7,14,(11,15),4,false,false⟩,⟨7,14,(12,14),5,false,false⟩,⟨2,14,(12,15),3,true,true⟩],[
  ([(4,7)],[]),
  ([(0,6)],[]),
  ([(1,14)],[]),
  ([(10,13)],[]),
  ([(2,15)],[]),
  ([(13,15)],[]),
  ([(8,11),(4,9)],[.inl ((8,11),(4,9),C8RimCover.word 4 5 6 7 8 11 10 9)]),
  ([(0,13),(9,14)],[.inl ((0,13),(9,14),C8RimCover.word 9 10 11 12 13 0 15 14)]),
  ([(5,8),(7,12)],[.inl ((5,8),(7,12),C8RimCover.word 5 6 7 12 11 10 9 8)]),
  ([(11,14),(2,13)],[.inl ((11,14),(2,13),C8RimCover.word 11 12 13 2 1 0 15 14)]),
  ([(2,5),(3,14)],[.inl ((2,5),(3,14),C8RimCover.word 3 4 5 2 1 0 15 14)]),
  ([(0,3),(2,7)],[.inl ((0,3),(2,7),C8RimCover.word 0 1 2 7 6 5 4 3)]),
  ([(3,6),(5,10)],[.inl ((3,6),(5,10),C8RimCover.word 3 4 5 10 9 8 7 6)]),
  ([(9,12)],[]),
  ([(6,9),(8,13)],[.inl ((6,9),(8,13),C8RimCover.word 6 7 8 13 12 11 10 9)]),
  ([(3,8),(7,10)],[.inl ((3,8),(7,10),C8RimCover.word 3 4 5 6 7 10 9 8)]),
]⟩
private theorem check6 : C8AdaptiveRimCover.Checked p6 cover6 32 := by
  constructor <;> decide +kernel

private def p9 : List (Fin 16) := [0,2,7,9,11]
private def cover9 : C8AdaptiveRimCover.Plan 16 := ⟨[⟨2,11,(0,2),0,false,false⟩,⟨2,7,(0,4),2,true,true⟩,⟨2,9,(0,6),2,true,true⟩,⟨2,11,(0,8),2,true,true⟩,⟨2,7,(0,10),2,true,false⟩,⟨2,9,(0,12),2,true,false⟩,⟨2,11,(0,14),2,true,false⟩,⟨2,7,(1,3),1,true,true⟩,⟨2,9,(1,5),1,true,true⟩,⟨0,2,(1,6),1,false,false⟩,⟨2,11,(1,7),1,true,true⟩,⟨2,7,(1,11),1,true,false⟩,⟨0,2,(1,12),4,true,true⟩,⟨2,9,(1,13),1,true,false⟩,⟨2,11,(1,15),1,true,false⟩,⟨2,9,(2,4),0,false,true⟩,⟨2,11,(2,6),0,false,true⟩,⟨0,11,(2,8),2,false,true⟩,⟨0,7,(2,10),2,false,false⟩,⟨2,7,(2,12),0,false,false⟩,⟨2,9,(2,14),0,false,false⟩,⟨2,9,(3,5),1,false,true⟩,⟨2,11,(3,7),1,false,true⟩,⟨7,9,(3,8),4,true,true⟩,⟨0,11,(3,9),3,false,true⟩,⟨2,7,(3,11),1,false,false⟩,⟨2,9,(3,13),1,false,false⟩,⟨2,11,(3,15),1,false,false⟩,⟨2,9,(4,6),2,false,true⟩,⟨2,11,(4,8),2,false,true⟩,⟨7,11,(4,9),3,true,true⟩,⟨2,7,(4,10),2,false,false⟩,⟨2,9,(4,12),2,false,false⟩,⟨2,11,(4,14),2,false,false⟩,⟨2,9,(5,7),3,false,true⟩,⟨7,11,(5,8),2,true,true⟩,⟨2,11,(5,9),3,false,true⟩,⟨9,11,(5,10),4,true,true⟩,⟨2,9,(5,11),3,false,false⟩,⟨2,11,(5,13),3,false,false⟩,⟨2,7,(5,15),3,true,true⟩,⟨2,9,(6,8),4,false,true⟩,⟨2,11,(6,10),4,false,true⟩,⟨2,11,(6,12),4,false,false⟩,⟨2,7,(6,14),4,true,true⟩,⟨2,9,(7,9),5,false,false⟩,⟨2,11,(7,11),5,false,false⟩,⟨2,7,(7,13),5,true,false⟩,⟨2,9,(7,15),3,true,true⟩,⟨0,9,(8,12),4,true,true⟩,⟨7,9,(8,13),1,false,false⟩,⟨2,9,(8,14),4,true,true⟩,⟨0,9,(9,11),5,true,false⟩,⟨2,9,(9,13),5,true,false⟩,⟨7,11,(9,14),2,false,false⟩,⟨2,11,(9,15),3,true,true⟩,⟨0,11,(10,12),4,true,true⟩,⟨7,11,(10,13),3,false,false⟩,⟨2,11,(10,14),4,true,true⟩,⟨9,11,(10,15),1,false,false⟩,⟨2,11,(11,13),5,true,false⟩,⟨2,9,(11,15),3,true,false⟩,⟨2,11,(12,14),4,true,false⟩,⟨2,11,(13,15),3,true,false⟩],[
  ([(8,10)],[]),
  ([(1,9)],[]),
  ([(8,11)],[]),
  ([(7,10)],[]),
  ([(12,15),(3,14)],[.inl ((12,15),(3,14),C8RimCover.word 12 13 14 3 2 1 0 15)]),
  ([(2,5)],[]),
  ([(1,14),(0,5)],[.inl ((1,14),(0,5),C8RimCover.word 1 2 3 4 5 0 15 14)]),
  ([(0,13),(4,15)],[.inl ((0,13),(4,15),C8RimCover.word 0 1 2 3 4 15 14 13)]),
  ([(3,6)],[]),
  ([(1,4),(2,13)],[.inl ((1,4),(2,13),C8RimCover.word 2 3 4 1 0 15 14 13)]),
  ([(6,9),(2,7)],[.inl ((6,9),(2,7),C8RimCover.word 2 3 4 5 6 9 8 7)]),
  ([(0,3)],[]),
  ([(7,12),(11,14)],[.inl ((7,12),(11,14),C8RimCover.word 7 8 9 10 11 14 13 12)]),
  ([(9,12),(0,11)],[.inl ((9,12),(0,11),C8RimCover.word 9 10 11 0 15 14 13 12)]),
  ([(2,15)],[]),
  ([(4,7),(6,11)],[.inl ((4,7),(6,11),C8RimCover.word 4 5 6 11 10 9 8 7)]),
]⟩
private theorem check9 : C8AdaptiveRimCover.Checked p9 cover9 32 := by
  constructor <;> decide +kernel

private def p12 : List (Fin 16) := [0,2,9,11,13]
private def cover12 : C8AdaptiveRimCover.Plan 16 := ⟨[⟨2,11,(0,2),0,false,false⟩,⟨2,13,(0,4),2,false,false⟩,⟨2,9,(0,6),2,true,true⟩,⟨2,11,(0,8),2,true,true⟩,⟨2,13,(0,10),2,true,true⟩,⟨9,13,(0,11),2,false,false⟩,⟨2,9,(0,12),2,true,false⟩,⟨2,11,(0,14),2,true,false⟩,⟨2,13,(1,3),1,false,false⟩,⟨2,9,(1,5),1,true,true⟩,⟨0,2,(1,6),1,false,false⟩,⟨2,11,(1,7),1,true,true⟩,⟨2,13,(1,9),1,true,true⟩,⟨11,13,(1,12),1,false,false⟩,⟨2,9,(1,13),1,true,false⟩,⟨2,11,(1,15),1,true,false⟩,⟨2,9,(2,4),0,false,true⟩,⟨2,11,(2,6),0,false,true⟩,⟨2,13,(2,8),0,false,true⟩,⟨0,13,(2,10),2,false,true⟩,⟨0,9,(2,12),2,false,false⟩,⟨2,9,(2,14),0,false,false⟩,⟨2,9,(3,5),1,false,true⟩,⟨2,11,(3,7),1,false,true⟩,⟨2,13,(3,9),1,false,true⟩,⟨0,13,(3,11),3,false,true⟩,⟨2,9,(3,13),1,false,false⟩,⟨2,11,(3,15),1,false,false⟩,⟨2,9,(4,6),2,false,true⟩,⟨2,11,(4,8),2,false,true⟩,⟨2,13,(4,10),2,false,true⟩,⟨2,9,(4,12),2,false,false⟩,⟨2,11,(4,14),2,false,false⟩,⟨2,9,(5,7),3,false,true⟩,⟨2,11,(5,9),3,false,true⟩,⟨9,11,(5,10),4,true,true⟩,⟨2,13,(5,11),3,false,true⟩,⟨2,11,(5,13),3,false,false⟩,⟨2,13,(5,15),3,false,false⟩,⟨2,9,(6,8),4,false,true⟩,⟨2,11,(6,10),4,false,true⟩,⟨9,13,(6,11),3,true,true⟩,⟨2,13,(6,12),4,false,true⟩,⟨2,13,(6,14),4,false,false⟩,⟨2,9,(7,9),5,false,false⟩,⟨9,13,(7,10),2,true,true⟩,⟨2,11,(7,11),5,false,false⟩,⟨11,13,(7,12),4,true,true⟩,⟨2,13,(7,13),5,false,false⟩,⟨2,9,(7,15),3,true,true⟩,⟨0,9,(8,12),4,true,true⟩,⟨2,9,(8,14),4,true,true⟩,⟨0,9,(9,11),5,true,false⟩,⟨2,9,(9,13),5,true,false⟩,⟨2,11,(9,15),3,true,true⟩,⟨0,11,(10,12),4,true,true⟩,⟨2,11,(10,14),4,true,true⟩,⟨9,11,(10,15),1,false,false⟩,⟨2,11,(11,13),5,true,false⟩,⟨2,13,(11,15),3,true,true⟩,⟨2,13,(12,14),4,true,true⟩,⟨9,13,(12,15),3,false,false⟩,⟨2,11,(13,15),3,true,false⟩],[
  ([(2,15)],[]),
  ([(9,12)],[]),
  ([(1,11)],[]),
  ([(5,8)],[]),
  ([(8,10)],[]),
  ([(10,13)],[]),
  ([(8,11),(4,9)],[.inl ((8,11),(4,9),C8RimCover.word 4 5 6 7 8 11 10 9)]),
  ([(4,7),(0,5)],[.inl ((4,7),(0,5),C8RimCover.word 0 1 2 3 4 7 6 5)]),
  ([(1,14)],[]),
  ([(0,3),(2,7)],[.inl ((0,3),(2,7),C8RimCover.word 0 1 2 7 6 5 4 3)]),
  ([(2,5),(3,14)],[.inl ((2,5),(3,14),C8RimCover.word 3 4 5 2 1 0 15 14)]),
  ([(6,9),(8,13)],[.inl ((6,9),(8,13),C8RimCover.word 6 7 8 13 12 11 10 9)]),
  ([(11,14),(2,13)],[.inl ((11,14),(2,13),C8RimCover.word 11 12 13 2 1 0 15 14)]),
  ([(1,4),(3,8)],[.inl ((1,4),(3,8),C8RimCover.word 1 2 3 8 7 6 5 4)]),
  ([(3,6),(4,15)],[.inl ((3,6),(4,15),C8RimCover.word 4 5 6 3 2 1 0 15)]),
  ([(0,13),(9,14)],[.inl ((0,13),(9,14),C8RimCover.word 9 10 11 12 13 0 15 14)]),
]⟩
private theorem check12 : C8AdaptiveRimCover.Checked p12 cover12 32 := by
  constructor <;> decide +kernel

private def p13 : List (Fin 16) := [0,2,9,11,14]
private def cover13 : C8AdaptiveRimCover.Plan 16 := ⟨[⟨2,11,(0,2),0,false,false⟩,⟨0,9,(0,4),0,false,true⟩,⟨2,14,(0,5),3,false,false⟩,⟨9,14,(0,6),3,true,false⟩,⟨11,14,(0,8),3,true,false⟩,⟨2,14,(0,11),2,true,true⟩,⟨9,14,(0,12),3,false,false⟩,⟨2,11,(0,14),2,true,false⟩,⟨2,14,(1,4),2,false,false⟩,⟨2,9,(1,5),1,true,true⟩,⟨0,2,(1,6),1,false,false⟩,⟨9,14,(1,7),2,true,false⟩,⟨11,14,(1,9),2,true,false⟩,⟨9,14,(1,11),2,false,false⟩,⟨0,2,(1,12),4,true,true⟩,⟨11,14,(1,13),2,false,false⟩,⟨2,11,(1,15),1,true,false⟩,⟨2,9,(2,4),0,false,true⟩,⟨2,11,(2,6),0,false,true⟩,⟨9,14,(2,8),1,true,false⟩,⟨11,14,(2,10),1,true,false⟩,⟨11,14,(2,12),1,false,false⟩,⟨2,9,(2,14),0,false,false⟩,⟨2,9,(3,5),1,false,true⟩,⟨2,11,(3,7),1,false,true⟩,⟨9,14,(3,9),0,false,false⟩,⟨11,14,(3,11),0,false,false⟩,⟨2,9,(3,13),1,false,false⟩,⟨2,11,(3,15),1,false,false⟩,⟨2,9,(4,6),2,false,true⟩,⟨2,11,(4,8),2,false,true⟩,⟨0,11,(4,10),4,false,true⟩,⟨2,9,(4,12),2,false,false⟩,⟨9,14,(4,14),5,true,false⟩,⟨0,14,(4,15),4,false,false⟩,⟨2,9,(5,7),3,false,true⟩,⟨2,11,(5,9),3,false,true⟩,⟨9,11,(5,10),4,true,true⟩,⟨2,9,(5,11),3,false,false⟩,⟨9,14,(5,13),4,true,true⟩,⟨9,14,(5,15),4,true,false⟩,⟨2,9,(6,8),4,false,true⟩,⟨2,11,(6,10),4,false,true⟩,⟨9,14,(6,12),3,true,true⟩,⟨11,14,(6,14),5,true,false⟩,⟨2,9,(7,9),5,false,false⟩,⟨9,14,(7,11),2,true,true⟩,⟨11,14,(7,13),4,true,true⟩,⟨11,14,(7,15),4,true,false⟩,⟨9,14,(8,10),1,true,true⟩,⟨11,14,(8,12),3,true,true⟩,⟨2,9,(8,14),4,true,true⟩,⟨0,9,(9,11),5,true,false⟩,⟨2,9,(9,13),5,true,false⟩,⟨2,11,(9,15),3,true,true⟩,⟨0,11,(10,12),4,true,true⟩,⟨2,11,(10,14),4,true,true⟩,⟨9,11,(10,15),1,false,false⟩,⟨2,11,(11,13),5,true,false⟩,⟨2,9,(11,15),3,true,false⟩,⟨2,11,(12,14),4,true,false⟩,⟨2,14,(12,15),3,true,true⟩,⟨9,14,(13,15),4,false,false⟩],[
  ([(0,10)],[]),
  ([(3,6)],[]),
  ([(1,3)],[]),
  ([(1,14)],[]),
  ([(2,15)],[]),
  ([(9,12)],[]),
  ([(10,13),(6,11)],[.inl ((10,13),(6,11),C8RimCover.word 6 7 8 9 10 13 12 11)]),
  ([(4,7)],[]),
  ([(5,8),(7,12)],[.inl ((5,8),(7,12),C8RimCover.word 5 6 7 12 11 10 9 8)]),
  ([(8,11),(4,9)],[.inl ((8,11),(4,9),C8RimCover.word 4 5 6 7 8 11 10 9)]),
  ([(2,5),(3,14)],[.inl ((2,5),(3,14),C8RimCover.word 3 4 5 2 1 0 15 14)]),
  ([(0,13),(9,14)],[.inl ((0,13),(9,14),C8RimCover.word 9 10 11 12 13 0 15 14)]),
  ([(7,10),(3,8)],[.inl ((7,10),(3,8),C8RimCover.word 3 4 5 6 7 10 9 8)]),
  ([(11,14),(2,13)],[.inl ((11,14),(2,13),C8RimCover.word 11 12 13 2 1 0 15 14)]),
  ([(0,3),(2,7)],[.inl ((0,3),(2,7),C8RimCover.word 0 1 2 7 6 5 4 3)]),
  ([(8,13),(6,9)],[.inl ((8,13),(6,9),C8RimCover.word 6 7 8 13 12 11 10 9)]),
]⟩
private theorem check13 : C8AdaptiveRimCover.Checked p13 cover13 32 := by
  constructor <;> decide +kernel

private def p17 : List (Fin 16) := [0,3,5,12,14]
private def cover17 : C8AdaptiveRimCover.Plan 16 := ⟨[⟨5,14,(0,2),3,true,false⟩,⟨5,12,(0,4),1,true,false⟩,⟨5,12,(0,6),1,false,false⟩,⟨5,14,(0,8),3,false,false⟩,⟨3,12,(0,10),3,true,true⟩,⟨5,12,(0,12),5,true,false⟩,⟨5,14,(0,14),5,true,false⟩,⟨5,14,(1,3),2,true,false⟩,⟨5,12,(1,5),0,false,false⟩,⟨5,14,(1,7),2,false,false⟩,⟨3,12,(1,9),2,true,true⟩,⟨5,12,(1,11),4,true,true⟩,⟨5,14,(1,13),4,true,true⟩,⟨5,14,(1,15),4,true,false⟩,⟨5,14,(2,4),1,true,false⟩,⟨5,14,(2,6),1,false,false⟩,⟨3,12,(2,8),1,true,true⟩,⟨5,12,(2,10),3,true,true⟩,⟨5,14,(2,12),3,true,true⟩,⟨12,14,(2,13),1,false,false⟩,⟨5,12,(2,14),3,true,false⟩,⟨0,12,(2,15),2,false,false⟩,⟨5,14,(3,5),0,false,false⟩,⟨3,12,(3,7),0,false,true⟩,⟨5,12,(3,9),2,true,true⟩,⟨5,14,(3,11),2,true,true⟩,⟨0,5,(3,13),3,true,true⟩,⟨0,12,(3,14),3,false,false⟩,⟨5,12,(3,15),2,true,false⟩,⟨0,5,(4,6),4,false,false⟩,⟨5,12,(4,8),1,true,true⟩,⟨3,5,(4,9),1,false,false⟩,⟨5,14,(4,10),1,true,true⟩,⟨0,5,(4,12),4,true,true⟩,⟨3,5,(4,15),4,true,true⟩,⟨5,12,(5,7),0,false,true⟩,⟨5,14,(5,9),0,false,true⟩,⟨3,14,(5,11),2,false,true⟩,⟨0,3,(5,13),3,true,false⟩,⟨3,12,(5,15),2,false,false⟩,⟨5,12,(6,8),1,false,true⟩,⟨5,14,(6,10),1,false,true⟩,⟨3,14,(6,12),3,false,true⟩,⟨3,12,(6,14),3,false,false⟩,⟨5,12,(7,9),2,false,true⟩,⟨5,14,(7,11),2,false,true⟩,⟨3,14,(7,13),4,false,true⟩,⟨5,12,(7,15),2,false,false⟩,⟨5,12,(8,10),3,false,true⟩,⟨5,14,(8,12),3,false,true⟩,⟨12,14,(8,13),4,true,true⟩,⟨5,12,(8,14),3,false,false⟩,⟨5,12,(9,11),4,false,true⟩,⟨5,14,(9,13),4,false,true⟩,⟨0,12,(9,14),2,true,true⟩,⟨5,14,(9,15),4,false,false⟩,⟨5,12,(10,12),5,false,false⟩,⟨0,12,(10,13),3,true,true⟩,⟨5,14,(10,14),5,false,false⟩,⟨0,14,(10,15),1,true,true⟩,⟨3,12,(11,15),4,true,true⟩,⟨3,12,(12,14),5,true,false⟩,⟨3,14,(13,15),4,true,true⟩],[
  ([(4,14)],[]),
  ([(11,13)],[]),
  ([(12,15)],[]),
  ([(2,5)],[]),
  ([(0,13)],[]),
  ([(8,11)],[]),
  ([(7,10),(3,8)],[.inl ((7,10),(3,8),C8RimCover.word 3 4 5 6 7 10 9 8)]),
  ([(1,4)],[]),
  ([(1,14),(0,5)],[.inl ((1,14),(0,5),C8RimCover.word 1 2 3 4 5 0 15 14)]),
  ([(3,6),(5,10)],[.inl ((3,6),(5,10),C8RimCover.word 3 4 5 10 9 8 7 6)]),
  ([(9,12),(0,11)],[.inl ((9,12),(0,11),C8RimCover.word 9 10 11 0 15 14 13 12)]),
  ([(11,14),(7,12)],[.inl ((11,14),(7,12),C8RimCover.word 7 8 9 10 11 14 13 12)]),
  ([(4,7),(6,11)],[.inl ((4,7),(6,11),C8RimCover.word 4 5 6 11 10 9 8 7)]),
  ([(5,8),(1,6)],[.inl ((5,8),(1,6),C8RimCover.word 1 2 3 4 5 8 7 6)]),
  ([(6,9),(2,7)],[.inl ((6,9),(2,7),C8RimCover.word 2 3 4 5 6 9 8 7)]),
  ([(0,3),(1,12)],[.inl ((0,3),(1,12),C8RimCover.word 1 2 3 0 15 14 13 12)]),
]⟩
private theorem check17 : C8AdaptiveRimCover.Checked p17 cover17 32 := by
  constructor <;> decide +kernel

private def p28 : List (Fin 16) := [0,7,9,11,14]
private def cover28 : C8AdaptiveRimCover.Plan 16 := ⟨[⟨0,7,(0,2),0,false,true⟩,⟨7,14,(0,4),3,true,false⟩,⟨9,14,(0,6),3,true,false⟩,⟨11,14,(0,8),3,true,false⟩,⟨7,14,(0,10),3,false,false⟩,⟨9,14,(0,12),3,false,false⟩,⟨0,9,(0,14),0,false,false⟩,⟨0,7,(1,3),1,false,true⟩,⟨7,14,(1,5),2,true,false⟩,⟨9,14,(1,7),2,true,false⟩,⟨11,14,(1,9),2,true,false⟩,⟨9,14,(1,11),2,false,false⟩,⟨11,14,(1,13),2,false,false⟩,⟨0,11,(1,15),1,false,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨7,14,(2,6),1,true,false⟩,⟨9,14,(2,8),1,true,false⟩,⟨11,14,(2,10),1,true,false⟩,⟨11,14,(2,12),1,false,false⟩,⟨7,14,(2,14),5,true,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨7,14,(3,7),0,false,false⟩,⟨7,9,(3,8),4,true,true⟩,⟨9,14,(3,9),0,false,false⟩,⟨11,14,(3,11),0,false,false⟩,⟨7,14,(3,13),4,true,true⟩,⟨7,14,(3,15),4,true,false⟩,⟨0,7,(4,6),4,false,true⟩,⟨0,9,(4,8),4,false,true⟩,⟨7,11,(4,9),3,true,true⟩,⟨0,11,(4,10),4,false,true⟩,⟨7,14,(4,12),3,true,true⟩,⟨9,14,(4,14),5,true,false⟩,⟨0,14,(4,15),4,false,false⟩,⟨0,7,(5,7),5,false,false⟩,⟨7,11,(5,8),2,true,true⟩,⟨0,9,(5,9),5,false,false⟩,⟨9,11,(5,10),4,true,true⟩,⟨7,14,(5,11),2,true,true⟩,⟨9,14,(5,13),4,true,true⟩,⟨9,14,(5,15),4,true,false⟩,⟨7,14,(6,10),1,true,true⟩,⟨9,14,(6,12),3,true,true⟩,⟨11,14,(6,14),5,true,false⟩,⟨7,14,(7,9),0,false,true⟩,⟨9,14,(7,11),2,true,true⟩,⟨11,14,(7,13),4,true,true⟩,⟨11,14,(7,15),4,true,false⟩,⟨9,14,(8,10),1,true,true⟩,⟨11,14,(8,12),3,true,true⟩,⟨7,9,(8,13),1,false,false⟩,⟨0,11,(8,14),2,true,true⟩,⟨7,14,(9,11),2,false,true⟩,⟨0,11,(9,13),3,true,true⟩,⟨7,11,(9,14),2,false,false⟩,⟨7,14,(10,12),3,false,true⟩,⟨7,11,(10,13),3,false,false⟩,⟨0,7,(10,14),2,true,false⟩,⟨9,11,(10,15),1,false,false⟩,⟨7,14,(11,13),4,false,true⟩,⟨7,14,(11,15),4,false,false⟩,⟨7,14,(12,14),5,false,false⟩,⟨9,14,(13,15),4,false,false⟩],[
  ([(9,15)],[]),
  ([(7,10)],[]),
  ([(8,11)],[]),
  ([(3,6)],[]),
  ([(6,8)],[]),
  ([(0,13)],[]),
  ([(12,15),(3,14)],[.inl ((12,15),(3,14),C8RimCover.word 12 13 14 3 2 1 0 15)]),
  ([(2,5)],[]),
  ([(9,12),(0,11)],[.inl ((9,12),(0,11),C8RimCover.word 9 10 11 0 15 14 13 12)]),
  ([(1,4),(2,13)],[.inl ((1,4),(2,13),C8RimCover.word 2 3 4 1 0 15 14 13)]),
  ([(6,9),(2,7)],[.inl ((6,9),(2,7),C8RimCover.word 2 3 4 5 6 9 8 7)]),
  ([(1,14),(0,5)],[.inl ((1,14),(0,5),C8RimCover.word 1 2 3 4 5 0 15 14)]),
  ([(0,3),(1,12)],[.inl ((0,3),(1,12),C8RimCover.word 1 2 3 0 15 14 13 12)]),
  ([(4,7),(6,11)],[.inl ((4,7),(6,11),C8RimCover.word 4 5 6 11 10 9 8 7)]),
  ([(2,15),(1,6)],[.inl ((2,15),(1,6),C8RimCover.word 2 3 4 5 6 1 0 15)]),
  ([(7,12),(11,14)],[.inl ((7,12),(11,14),C8RimCover.word 7 8 9 10 11 14 13 12)]),
]⟩
private theorem check28 : C8AdaptiveRimCover.Checked p28 cover28 32 := by
  constructor <;> decide +kernel

private def p29 : List (Fin 16) := [0,7,9,12,14]
private def cover29 : C8AdaptiveRimCover.Plan 16 := ⟨[⟨0,7,(0,2),0,false,true⟩,⟨7,14,(0,4),3,true,false⟩,⟨9,14,(0,6),3,true,false⟩,⟨9,12,(0,8),1,true,false⟩,⟨9,12,(0,10),1,false,false⟩,⟨9,14,(0,12),3,false,false⟩,⟨0,9,(0,14),0,false,false⟩,⟨0,7,(1,3),1,false,true⟩,⟨7,14,(1,5),2,true,false⟩,⟨9,14,(1,7),2,true,false⟩,⟨9,12,(1,9),0,false,false⟩,⟨9,14,(1,11),2,false,false⟩,⟨0,9,(1,13),1,false,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨7,14,(2,6),1,true,false⟩,⟨9,14,(2,8),1,true,false⟩,⟨9,14,(2,10),1,false,false⟩,⟨7,12,(2,12),5,true,false⟩,⟨12,14,(2,13),1,false,false⟩,⟨7,14,(2,14),5,true,false⟩,⟨0,12,(2,15),2,false,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨7,14,(3,7),0,false,false⟩,⟨7,9,(3,8),4,true,true⟩,⟨9,14,(3,9),0,false,false⟩,⟨7,12,(3,11),4,true,true⟩,⟨7,14,(3,13),4,true,true⟩,⟨0,12,(3,14),3,false,false⟩,⟨7,14,(3,15),4,true,false⟩,⟨0,7,(4,6),4,false,true⟩,⟨0,9,(4,8),4,false,true⟩,⟨7,12,(4,10),3,true,true⟩,⟨9,12,(4,12),5,true,false⟩,⟨9,14,(4,14),5,true,false⟩,⟨0,14,(4,15),4,false,false⟩,⟨0,7,(5,7),5,false,false⟩,⟨7,12,(5,9),2,true,true⟩,⟨9,12,(5,11),4,true,true⟩,⟨9,14,(5,13),4,true,true⟩,⟨9,14,(5,15),4,true,false⟩,⟨7,12,(6,8),1,true,true⟩,⟨9,12,(6,10),3,true,true⟩,⟨9,14,(6,12),3,true,true⟩,⟨9,12,(6,14),3,true,false⟩,⟨7,14,(7,9),0,false,true⟩,⟨9,14,(7,11),2,true,true⟩,⟨0,9,(7,13),3,true,true⟩,⟨9,12,(7,15),2,true,false⟩,⟨9,14,(8,10),1,true,true⟩,⟨0,9,(8,12),4,true,true⟩,⟨12,14,(8,13),4,true,true⟩,⟨7,14,(9,11),2,false,true⟩,⟨0,7,(9,13),3,true,false⟩,⟨0,12,(9,14),2,true,true⟩,⟨7,12,(9,15),2,false,false⟩,⟨7,14,(10,12),3,false,true⟩,⟨0,12,(10,13),3,true,true⟩,⟨7,12,(10,14),3,false,false⟩,⟨0,14,(10,15),1,true,true⟩,⟨7,14,(11,13),4,false,true⟩,⟨9,12,(11,15),2,false,false⟩,⟨7,14,(12,14),5,false,false⟩,⟨9,14,(13,15),4,false,false⟩],[
  ([(1,4)],[]),
  ([(0,13)],[]),
  ([(1,15)],[]),
  ([(12,15)],[]),
  ([(7,10)],[]),
  ([(8,14)],[]),
  ([(2,5),(4,9)],[.inl ((2,5),(4,9),C8RimCover.word 2 3 4 9 8 7 6 5)]),
  ([(8,11)],[]),
  ([(11,14),(7,12)],[.inl ((11,14),(7,12),C8RimCover.word 7 8 9 10 11 14 13 12)]),
  ([(1,14),(0,5)],[.inl ((1,14),(0,5),C8RimCover.word 1 2 3 4 5 0 15 14)]),
  ([(4,7),(6,11)],[.inl ((4,7),(6,11),C8RimCover.word 4 5 6 11 10 9 8 7)]),
  ([(5,8),(1,6)],[.inl ((5,8),(1,6),C8RimCover.word 1 2 3 4 5 8 7 6)]),
  ([(3,6),(5,10)],[.inl ((3,6),(5,10),C8RimCover.word 3 4 5 10 9 8 7 6)]),
  ([(9,12),(0,11)],[.inl ((9,12),(0,11),C8RimCover.word 9 10 11 0 15 14 13 12)]),
  ([(6,9),(2,7)],[.inl ((6,9),(2,7),C8RimCover.word 2 3 4 5 6 9 8 7)]),
  ([(0,3),(1,12)],[.inl ((0,3),(1,12),C8RimCover.word 1 2 3 0 15 14 13 12)]),
]⟩
private theorem check29 : C8AdaptiveRimCover.Checked p29 cover29 32 := by
  constructor <;> decide +kernel

private def cells : List (Cell sharedRows16 32) := [
  .unique ⟨p0,cover0,check0⟩,
  .shared ⟨[0,2,4,7,11],[⟨2,11,(0,14),2,true,false⟩,⟨4,11,(5,15),1,false,false⟩,⟨2,7,(1,3),1,true,true⟩,⟨2,7,(2,12),0,false,false⟩,⟨4,7,(1,5),3,true,true⟩,⟨2,11,(4,8),2,false,true⟩,⟨4,11,(1,13),3,true,false⟩,⟨4,11,(0,4),0,false,false⟩,⟨2,11,(1,15),1,true,false⟩,⟨4,11,(0,10),4,true,true⟩,⟨0,7,(3,5),3,false,true⟩,⟨2,11,(4,14),2,false,false⟩,⟨4,11,(3,7),1,true,true⟩,⟨4,7,(6,10),2,false,false⟩,⟨4,11,(3,15),1,true,false⟩,⟨2,11,(2,6),0,false,true⟩,⟨4,11,(4,6),0,false,true⟩,⟨4,7,(5,11),1,false,false⟩,⟨7,11,(5,8),2,true,true⟩,⟨0,2,(1,6),1,false,false⟩,⟨2,11,(5,9),3,false,true⟩,⟨4,11,(8,12),4,false,false⟩,⟨2,11,(7,11),5,false,false⟩,⟨2,11,(10,14),4,true,true⟩,⟨4,11,(8,10),4,false,true⟩,⟨2,11,(9,15),3,true,true⟩,⟨0,11,(9,13),3,true,true⟩,⟨4,11,(0,12),4,true,false⟩,⟨0,11,(10,12),4,true,true⟩,⟨2,7,(1,11),1,true,false⟩,⟨2,11,(11,13),5,true,false⟩,⟨2,11,(6,12),4,false,false⟩,⟨4,11,(11,15),5,true,false⟩,⟨4,11,(2,14),2,true,false⟩,⟨2,11,(0,2),0,false,false⟩,⟨2,11,(1,7),1,true,true⟩,⟨4,7,(3,11),1,true,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨0,11,(3,9),3,false,true⟩,⟨2,11,(5,13),3,false,false⟩,⟨4,11,(5,7),1,false,true⟩,⟨4,7,(0,6),4,true,true⟩,⟨4,7,(2,10),2,true,false⟩,⟨4,11,(6,8),2,false,true⟩,⟨4,11,(7,13),3,false,false⟩,⟨4,11,(1,9),3,true,true⟩,⟨4,11,(7,9),3,false,true⟩,⟨4,11,(2,8),2,true,true⟩,⟨4,11,(6,14),2,false,false⟩,⟨4,11,(9,11),5,false,false⟩,⟨2,7,(4,10),2,false,false⟩,⟨4,7,(0,8),4,true,false⟩,⟨2,11,(12,14),4,true,false⟩,⟨0,11,(3,13),3,false,false⟩,⟨4,7,(7,15),5,true,false⟩],by constructor <;> decide +kernel⟩,
  .unique ⟨p2,cover2,check2⟩,
  .shared ⟨[0,2,4,9,13],[⟨4,13,(0,14),4,true,false⟩,⟨2,13,(5,15),3,false,false⟩,⟨4,13,(1,3),1,true,false⟩,⟨4,9,(2,12),2,true,false⟩,⟨4,13,(1,5),1,false,false⟩,⟨4,13,(4,8),0,false,true⟩,⟨2,9,(1,13),1,true,false⟩,⟨2,13,(0,4),2,false,false⟩,⟨4,13,(1,15),3,true,false⟩,⟨4,9,(0,10),4,true,false⟩,⟨4,9,(3,5),1,true,true⟩,⟨4,9,(4,14),0,false,false⟩,⟨0,9,(3,7),3,false,true⟩,⟨4,13,(6,10),2,false,true⟩,⟨0,13,(3,15),3,false,false⟩,⟨4,9,(2,6),2,true,true⟩,⟨2,9,(4,6),2,false,true⟩,⟨2,13,(5,11),3,false,true⟩,⟨4,13,(5,9),1,false,true⟩,⟨4,13,(8,12),4,false,true⟩,⟨4,13,(7,11),3,false,true⟩,⟨2,9,(10,14),4,true,false⟩,⟨4,9,(8,10),4,false,false⟩,⟨4,9,(9,15),5,true,false⟩,⟨4,13,(9,13),5,false,false⟩,⟨4,13,(0,12),4,true,true⟩,⟨0,9,(10,12),4,true,false⟩,⟨4,13,(1,11),3,true,true⟩,⟨0,9,(11,13),3,true,false⟩,⟨4,9,(6,12),2,false,false⟩,⟨2,13,(11,15),3,true,true⟩,⟨2,9,(2,14),0,false,false⟩,⟨4,13,(0,2),2,true,false⟩,⟨4,9,(1,7),3,true,true⟩,⟨0,13,(3,11),3,false,true⟩,⟨4,13,(2,4),0,false,false⟩,⟨4,13,(3,9),1,true,true⟩,⟨4,9,(5,13),1,false,false⟩,⟨2,9,(5,7),3,false,true⟩,⟨4,13,(0,6),2,false,false⟩,⟨4,13,(2,10),2,true,true⟩,⟨2,9,(6,8),4,false,true⟩,⟨2,13,(7,13),5,false,false⟩,⟨2,13,(1,9),1,true,true⟩,⟨2,9,(7,9),5,false,false⟩,⟨2,13,(2,8),0,false,true⟩,⟨2,13,(6,14),4,false,false⟩,⟨0,9,(9,11),5,true,false⟩,⟨2,13,(4,10),2,false,true⟩,⟨4,9,(0,8),4,true,true⟩,⟨2,13,(12,14),4,true,true⟩,⟨4,9,(3,13),1,true,false⟩,⟨4,13,(7,15),3,false,false⟩,⟨4,13,(13,15),5,true,false⟩,⟨4,13,(8,14),4,false,false⟩,⟨2,9,(4,12),2,false,false⟩],by constructor <;> decide +kernel⟩,
  .unique ⟨p4,cover4,check4⟩,
  .unique ⟨p5,cover5,check5⟩,
  .unique ⟨p6,cover6,check6⟩,
  .shared ⟨[0,2,5,9,13],[⟨5,13,(0,13),5,true,false⟩,⟨5,13,(1,4),1,true,false⟩,⟨5,13,(2,15),3,true,false⟩,⟨5,13,(6,9),1,false,true⟩,⟨0,9,(0,14),0,false,false⟩,⟨2,13,(5,15),3,false,false⟩,⟨2,13,(1,3),1,false,false⟩,⟨0,9,(2,12),2,false,false⟩,⟨2,9,(1,5),1,true,true⟩,⟨2,5,(4,8),2,false,false⟩,⟨2,9,(1,13),1,true,false⟩,⟨2,13,(0,4),2,false,false⟩,⟨0,5,(1,15),1,true,true⟩,⟨2,13,(0,10),2,true,true⟩,⟨2,9,(3,5),1,false,true⟩,⟨2,5,(4,14),4,true,true⟩,⟨0,9,(3,7),3,false,true⟩,⟨2,9,(6,10),4,false,false⟩,⟨2,5,(3,15),3,true,true⟩,⟨0,9,(2,6),2,false,true⟩,⟨2,9,(4,6),2,false,true⟩,⟨2,13,(5,11),3,false,true⟩,⟨5,13,(5,8),0,false,true⟩,⟨5,13,(1,6),1,false,false⟩,⟨0,9,(5,9),5,false,false⟩,⟨0,9,(8,12),4,true,true⟩,⟨2,9,(9,13),5,true,false⟩,⟨2,9,(0,12),2,true,false⟩,⟨5,13,(10,13),5,false,false⟩,⟨9,13,(6,11),3,true,true⟩,⟨0,9,(11,13),3,true,false⟩,⟨2,13,(6,12),4,false,true⟩,⟨2,13,(11,15),3,true,true⟩,⟨2,9,(2,14),0,false,false⟩,⟨5,13,(0,3),2,true,false⟩,⟨5,9,(2,7),3,true,true⟩,⟨5,13,(1,12),4,true,true⟩,⟨2,9,(2,4),0,false,true⟩,⟨2,13,(3,9),1,false,true⟩,⟨2,5,(5,13),5,true,false⟩,⟨2,9,(5,7),3,false,true⟩,⟨2,9,(0,6),2,true,true⟩,⟨2,5,(2,10),0,false,false⟩,⟨2,9,(6,8),4,false,true⟩,⟨2,13,(7,13),5,false,false⟩,⟨2,13,(1,9),1,true,true⟩,⟨2,9,(7,9),5,false,false⟩,⟨2,13,(2,8),0,false,true⟩,⟨2,13,(6,14),4,false,false⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,2,5,9,14],[⟨2,14,(1,4),2,false,false⟩,⟨5,14,(0,14),5,true,false⟩,⟨9,14,(5,15),4,true,false⟩,⟨5,14,(1,3),2,true,false⟩,⟨5,14,(2,12),3,true,true⟩,⟨2,9,(1,5),1,true,true⟩,⟨2,5,(4,8),2,false,false⟩,⟨5,14,(1,13),4,true,true⟩,⟨0,9,(0,4),0,false,true⟩,⟨5,14,(1,15),4,true,false⟩,⟨0,5,(0,10),0,false,false⟩,⟨5,14,(3,5),0,false,false⟩,⟨9,14,(4,14),5,true,false⟩,⟨5,9,(3,6),2,true,true⟩,⟨0,14,(4,15),4,false,false⟩,⟨0,9,(3,7),3,false,true⟩,⟨5,14,(6,10),1,false,true⟩,⟨2,5,(3,15),3,true,true⟩,⟨5,14,(2,6),1,false,false⟩,⟨2,9,(4,6),2,false,true⟩,⟨2,9,(5,11),3,false,false⟩,⟨5,14,(5,9),0,false,true⟩,⟨5,14,(8,12),3,false,true⟩,⟨9,14,(7,11),2,true,true⟩,⟨5,14,(10,14),5,false,false⟩,⟨9,14,(8,10),1,true,true⟩,⟨5,14,(9,15),4,false,false⟩,⟨5,9,(8,11),3,false,false⟩,⟨0,14,(10,15),1,true,true⟩,⟨5,14,(9,13),4,false,true⟩,⟨9,14,(0,12),3,false,false⟩,⟨0,9,(10,12),4,true,false⟩,⟨9,14,(1,11),2,false,false⟩,⟨0,9,(11,13),3,true,false⟩,⟨9,14,(6,12),3,true,true⟩,⟨2,9,(11,15),3,true,false⟩,⟨2,9,(2,14),0,false,false⟩,⟨5,14,(0,2),3,true,false⟩,⟨9,14,(1,7),2,true,false⟩,⟨5,14,(3,11),2,true,true⟩,⟨5,14,(2,4),1,true,false⟩,⟨9,14,(3,9),0,false,false⟩,⟨9,14,(5,13),4,true,true⟩,⟨2,9,(5,7),3,false,true⟩,⟨9,14,(0,6),3,true,false⟩,⟨9,14,(2,10),1,false,false⟩,⟨2,9,(6,8),4,false,true⟩,⟨0,9,(7,13),3,true,true⟩,⟨2,5,(1,9),1,true,false⟩,⟨2,9,(7,9),5,false,false⟩,⟨9,14,(2,8),1,true,false⟩,⟨2,5,(6,14),4,true,false⟩],by constructor <;> decide +kernel⟩,
  .unique ⟨p9,cover9,check9⟩,
  .shared ⟨[0,2,7,9,14],[⟨2,14,(1,4),2,false,false⟩,⟨0,9,(0,14),0,false,false⟩,⟨9,14,(5,15),4,true,false⟩,⟨2,7,(1,3),1,true,true⟩,⟨2,7,(2,12),0,false,false⟩,⟨7,14,(1,5),2,true,false⟩,⟨0,9,(4,8),4,false,true⟩,⟨2,9,(1,13),1,true,false⟩,⟨7,14,(0,4),3,true,false⟩,⟨2,9,(3,5),1,false,true⟩,⟨9,14,(4,14),5,true,false⟩,⟨7,14,(3,7),0,false,false⟩,⟨7,14,(6,10),1,true,true⟩,⟨7,14,(3,15),4,true,false⟩,⟨7,14,(2,6),1,true,false⟩,⟨2,9,(4,6),2,false,true⟩,⟨7,14,(5,11),2,true,true⟩,⟨2,7,(5,9),3,false,false⟩,⟨0,9,(8,12),4,true,true⟩,⟨9,14,(7,11),2,true,true⟩,⟨2,9,(10,14),4,true,false⟩,⟨9,14,(8,10),1,true,true⟩,⟨2,7,(9,15),3,true,false⟩,⟨2,9,(9,13),5,true,false⟩,⟨9,14,(0,12),3,false,false⟩,⟨7,14,(10,12),3,false,true⟩,⟨9,14,(1,11),2,false,false⟩,⟨7,14,(11,13),4,false,true⟩,⟨9,14,(6,12),3,true,true⟩,⟨7,14,(11,15),4,false,false⟩,⟨7,14,(2,14),5,true,false⟩,⟨2,14,(12,15),3,true,true⟩,⟨7,9,(8,13),1,false,false⟩,⟨0,7,(0,2),0,false,true⟩,⟨9,14,(1,7),2,true,false⟩,⟨2,7,(3,11),1,false,false⟩,⟨2,9,(2,4),0,false,true⟩,⟨9,14,(3,9),0,false,false⟩,⟨9,14,(5,13),4,true,true⟩,⟨2,9,(5,7),3,false,true⟩,⟨9,14,(0,6),3,true,false⟩,⟨9,14,(2,10),1,false,false⟩,⟨2,9,(6,8),4,false,true⟩,⟨2,7,(7,13),5,true,false⟩,⟨7,14,(1,9),2,false,false⟩,⟨7,14,(7,9),0,false,true⟩,⟨9,14,(2,8),1,true,false⟩,⟨2,7,(6,14),4,true,true⟩,⟨7,14,(12,14),5,false,false⟩,⟨7,14,(3,13),4,true,true⟩,⟨2,9,(7,15),3,true,true⟩,⟨9,14,(13,15),4,false,false⟩,⟨2,9,(8,14),4,true,true⟩,⟨7,14,(4,12),3,true,true⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,2,7,11,14],[⟨2,14,(1,4),2,false,false⟩,⟨2,11,(0,14),2,true,false⟩,⟨2,7,(5,15),3,true,true⟩,⟨2,7,(1,3),1,true,true⟩,⟨11,14,(2,12),1,false,false⟩,⟨7,14,(1,5),2,true,false⟩,⟨2,11,(4,8),2,false,true⟩,⟨11,14,(1,13),2,false,false⟩,⟨7,14,(0,4),3,true,false⟩,⟨2,11,(1,15),1,true,false⟩,⟨7,14,(0,10),3,false,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨2,11,(4,14),2,false,false⟩,⟨7,14,(3,7),0,false,false⟩,⟨7,14,(6,10),1,true,true⟩,⟨7,14,(3,15),4,true,false⟩,⟨7,14,(2,6),1,true,false⟩,⟨0,7,(4,6),4,false,true⟩,⟨7,14,(5,11),2,true,true⟩,⟨7,11,(5,8),2,true,true⟩,⟨0,2,(1,6),1,false,false⟩,⟨2,11,(5,9),3,false,true⟩,⟨11,14,(8,12),3,true,true⟩,⟨2,11,(7,11),5,false,false⟩,⟨2,11,(10,14),4,true,true⟩,⟨7,14,(8,10),1,false,true⟩,⟨2,11,(9,15),3,true,true⟩,⟨0,11,(9,13),3,true,true⟩,⟨0,7,(0,12),0,false,false⟩,⟨7,14,(10,12),3,false,true⟩,⟨2,7,(1,11),1,true,false⟩,⟨7,14,(11,13),4,false,true⟩,⟨2,11,(6,12),4,false,false⟩,⟨7,14,(11,15),4,false,false⟩,⟨7,14,(2,14),5,true,false⟩,⟨2,11,(0,2),0,false,false⟩,⟨2,11,(1,7),1,true,true⟩,⟨11,14,(3,11),0,false,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨0,11,(3,9),3,false,true⟩,⟨2,11,(5,13),3,false,false⟩,⟨0,7,(5,7),5,false,false⟩,⟨0,11,(0,6),0,false,true⟩,⟨11,14,(2,10),1,true,false⟩,⟨2,7,(6,8),4,false,false⟩,⟨11,14,(7,13),4,true,true⟩,⟨11,14,(1,9),2,true,false⟩,⟨7,14,(7,9),0,false,true⟩,⟨7,14,(2,8),1,false,false⟩,⟨11,14,(6,14),5,true,false⟩,⟨7,14,(9,11),2,false,true⟩,⟨2,7,(4,10),2,false,false⟩,⟨11,14,(0,8),3,true,false⟩],by constructor <;> decide +kernel⟩,
  .unique ⟨p12,cover12,check12⟩,
  .unique ⟨p13,cover13,check13⟩,
  .shared ⟨[0,3,5,7,12],[⟨3,7,(1,4),2,true,true⟩,⟨0,12,(2,15),2,false,false⟩,⟨3,7,(6,9),3,false,false⟩,⟨3,12,(0,14),3,true,false⟩,⟨7,12,(5,15),2,true,false⟩,⟨3,12,(1,3),0,false,false⟩,⟨7,12,(2,12),5,true,false⟩,⟨5,12,(1,5),0,false,false⟩,⟨5,12,(4,8),1,true,true⟩,⟨5,12,(1,13),4,true,false⟩,⟨5,12,(0,4),1,true,false⟩,⟨3,12,(1,15),2,true,false⟩,⟨3,12,(0,10),3,true,true⟩,⟨0,7,(3,5),3,false,true⟩,⟨7,12,(4,14),3,true,false⟩,⟨3,12,(3,7),0,false,true⟩,⟨3,12,(6,10),3,false,true⟩,⟨5,12,(3,15),2,true,false⟩,⟨0,3,(2,6),2,false,false⟩,⟨0,7,(4,6),4,false,true⟩,⟨0,5,(5,11),5,true,false⟩,⟨7,12,(5,9),2,true,true⟩,⟨3,12,(8,12),5,false,false⟩,⟨3,12,(7,11),4,false,true⟩,⟨7,12,(10,14),3,false,false⟩,⟨5,12,(8,10),3,false,true⟩,⟨7,12,(9,15),2,false,false⟩,⟨5,12,(9,13),4,false,false⟩,⟨5,12,(0,12),5,true,false⟩,⟨5,12,(10,12),5,false,false⟩,⟨5,12,(1,11),4,true,true⟩,⟨0,12,(10,13),3,true,true⟩,⟨5,7,(6,11),1,false,false⟩,⟨7,12,(11,13),4,false,false⟩,⟨0,7,(6,12),4,true,true⟩,⟨3,12,(11,15),4,true,true⟩,⟨5,12,(2,14),3,true,false⟩,⟨3,12,(0,2),1,true,false⟩,⟨7,12,(1,7),0,false,false⟩,⟨7,12,(3,11),4,true,true⟩,⟨0,7,(2,4),2,false,true⟩,⟨5,12,(3,9),2,true,true⟩,⟨0,7,(5,13),3,true,true⟩,⟨5,12,(5,7),0,false,true⟩,⟨7,12,(0,6),1,true,false⟩,⟨5,12,(2,10),3,true,true⟩,⟨7,12,(6,8),1,true,true⟩,⟨3,12,(7,13),4,false,false⟩,⟨3,12,(1,9),2,true,true⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,3,5,7,14],[⟨3,7,(1,4),2,true,true⟩,⟨3,7,(6,9),3,false,false⟩,⟨5,14,(1,3),2,true,false⟩,⟨5,14,(2,12),3,true,true⟩,⟨7,14,(1,5),2,true,false⟩,⟨0,7,(4,8),4,false,false⟩,⟨5,14,(1,13),4,true,true⟩,⟨7,14,(0,4),3,true,false⟩,⟨5,14,(1,15),4,true,false⟩,⟨7,14,(0,10),3,false,false⟩,⟨5,14,(3,5),0,false,false⟩,⟨0,7,(4,14),2,true,true⟩,⟨7,14,(3,7),0,false,false⟩,⟨7,14,(6,10),1,true,true⟩,⟨7,14,(3,15),4,true,false⟩,⟨7,14,(2,6),1,true,false⟩,⟨0,7,(4,6),4,false,true⟩,⟨7,14,(5,11),2,true,true⟩,⟨5,14,(5,9),0,false,true⟩,⟨5,14,(8,12),3,false,true⟩,⟨5,14,(7,11),2,false,true⟩,⟨5,14,(10,14),5,false,false⟩,⟨7,14,(8,10),1,false,true⟩,⟨5,14,(9,15),4,false,false⟩,⟨5,14,(9,13),4,false,true⟩,⟨3,14,(0,12),3,true,true⟩,⟨7,14,(10,12),3,false,true⟩,⟨3,14,(1,11),2,true,true⟩,⟨7,14,(11,13),4,false,true⟩,⟨3,14,(6,12),3,false,true⟩,⟨7,14,(11,15),4,false,false⟩,⟨7,14,(2,14),5,true,false⟩,⟨5,14,(0,2),3,true,false⟩,⟨5,14,(1,7),2,false,false⟩,⟨5,14,(3,11),2,true,true⟩,⟨5,14,(2,4),1,true,false⟩,⟨3,14,(3,9),0,false,true⟩,⟨0,7,(5,13),3,true,true⟩,⟨0,7,(5,7),5,false,false⟩,⟨3,14,(0,6),3,false,false⟩,⟨3,14,(2,10),1,true,true⟩,⟨7,14,(7,9),0,false,true⟩,⟨7,14,(2,8),1,false,false⟩,⟨0,3,(6,14),2,true,false⟩,⟨7,14,(9,11),2,false,true⟩,⟨5,14,(4,10),1,true,true⟩,⟨5,14,(0,8),3,false,false⟩,⟨7,14,(12,14),5,false,false⟩,⟨7,14,(3,13),4,true,true⟩,⟨3,14,(7,15),4,false,false⟩,⟨3,14,(13,15),4,true,true⟩,⟨3,14,(8,14),5,false,false⟩,⟨7,14,(4,12),3,true,true⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,3,5,8,12],[⟨0,8,(0,13),0,false,false⟩,⟨0,8,(1,4),1,false,true⟩,⟨0,12,(2,15),2,false,false⟩,⟨0,8,(4,7),4,false,true⟩,⟨8,12,(6,9),2,true,true⟩,⟨3,12,(0,14),3,true,false⟩,⟨3,12,(5,15),2,false,false⟩,⟨3,12,(1,3),0,false,false⟩,⟨3,8,(2,12),1,true,false⟩,⟨5,12,(1,5),0,false,false⟩,⟨5,12,(4,8),1,true,true⟩,⟨5,12,(1,13),4,true,false⟩,⟨5,12,(0,4),1,true,false⟩,⟨3,12,(1,15),2,true,false⟩,⟨3,12,(0,10),3,true,true⟩,⟨0,8,(3,6),3,false,true⟩,⟨3,5,(4,15),4,true,true⟩,⟨3,12,(3,7),0,false,true⟩,⟨3,12,(6,10),3,false,true⟩,⟨5,12,(3,15),2,true,false⟩,⟨5,8,(2,6),3,true,true⟩,⟨0,5,(4,6),4,false,false⟩,⟨3,8,(5,11),2,false,false⟩,⟨3,12,(5,9),2,false,true⟩,⟨3,12,(8,12),5,false,false⟩,⟨5,12,(8,10),3,false,true⟩,⟨3,8,(9,15),4,true,false⟩,⟨0,8,(8,11),5,true,false⟩,⟨8,12,(10,15),2,false,false⟩,⟨5,12,(9,13),4,false,false⟩,⟨5,12,(0,12),5,true,false⟩,⟨5,12,(10,12),5,false,false⟩,⟨5,12,(1,11),4,true,true⟩,⟨3,12,(11,15),4,true,true⟩,⟨5,12,(2,14),3,true,false⟩,⟨3,12,(0,2),1,true,false⟩,⟨5,8,(1,7),4,true,true⟩,⟨5,8,(3,11),2,true,false⟩,⟨3,8,(2,4),1,true,true⟩,⟨5,12,(3,9),2,true,true⟩,⟨5,8,(5,13),0,false,false⟩,⟨0,8,(2,5),2,false,true⟩,⟨0,12,(3,14),3,false,false⟩,⟨3,5,(4,9),1,false,false⟩,⟨5,12,(5,7),0,false,true⟩,⟨5,12,(0,6),1,false,false⟩,⟨5,12,(2,10),3,true,true⟩],by constructor <;> decide +kernel⟩,
  .unique ⟨p17,cover17,check17⟩,
  .shared ⟨[0,3,7,11,14],[⟨3,11,(0,13),3,true,false⟩,⟨3,7,(1,4),2,true,true⟩,⟨3,11,(2,15),1,true,false⟩,⟨3,11,(4,7),1,false,true⟩,⟨3,11,(6,9),3,false,true⟩,⟨0,7,(1,3),1,false,true⟩,⟨11,14,(2,12),1,false,false⟩,⟨7,14,(1,5),2,true,false⟩,⟨0,7,(4,8),4,false,false⟩,⟨11,14,(1,13),2,false,false⟩,⟨7,14,(0,4),3,true,false⟩,⟨3,11,(1,14),2,true,false⟩,⟨3,7,(0,5),3,true,true⟩,⟨0,11,(1,15),1,false,false⟩,⟨7,14,(0,10),3,false,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨0,7,(4,14),2,true,true⟩,⟨3,11,(3,6),0,false,true⟩,⟨3,11,(4,15),1,false,false⟩,⟨7,14,(3,7),0,false,false⟩,⟨7,14,(6,10),1,true,true⟩,⟨7,14,(3,15),4,true,false⟩,⟨7,14,(2,6),1,true,false⟩,⟨0,7,(4,6),4,false,true⟩,⟨7,14,(5,11),2,true,true⟩,⟨0,7,(7,11),5,true,false⟩,⟨0,7,(10,14),2,true,false⟩,⟨3,11,(8,11),5,false,false⟩,⟨3,11,(10,15),4,true,true⟩,⟨0,11,(9,13),3,true,true⟩,⟨3,14,(0,12),3,true,true⟩,⟨7,14,(10,12),3,false,true⟩,⟨3,14,(1,11),2,true,true⟩,⟨7,14,(11,13),4,false,true⟩,⟨3,14,(6,12),3,false,true⟩,⟨7,14,(11,15),4,false,false⟩,⟨7,14,(2,14),5,true,false⟩,⟨0,7,(0,2),0,false,true⟩,⟨0,11,(1,7),1,false,true⟩,⟨11,14,(3,11),0,false,false⟩,⟨3,14,(2,4),1,false,false⟩,⟨3,14,(3,9),0,false,true⟩,⟨0,7,(5,13),3,true,true⟩,⟨0,7,(5,7),5,false,false⟩,⟨3,14,(0,6),3,false,false⟩,⟨11,14,(2,10),1,true,false⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,3,7,12,14],[⟨3,7,(1,4),2,true,true⟩,⟨0,12,(2,15),2,false,false⟩,⟨3,7,(6,9),3,false,false⟩,⟨3,12,(0,14),3,true,false⟩,⟨7,12,(5,15),2,true,false⟩,⟨3,12,(1,3),0,false,false⟩,⟨7,12,(2,12),5,true,false⟩,⟨7,14,(1,5),2,true,false⟩,⟨3,12,(4,8),1,false,true⟩,⟨0,3,(1,13),3,true,true⟩,⟨7,14,(0,4),3,true,false⟩,⟨3,12,(1,15),2,true,false⟩,⟨7,14,(0,10),3,false,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨7,12,(4,14),3,true,false⟩,⟨7,14,(3,7),0,false,false⟩,⟨7,14,(6,10),1,true,true⟩,⟨7,14,(3,15),4,true,false⟩,⟨7,14,(2,6),1,true,false⟩,⟨0,7,(4,6),4,false,true⟩,⟨7,14,(5,11),2,true,true⟩,⟨7,12,(5,9),2,true,true⟩,⟨3,12,(8,12),5,false,false⟩,⟨3,12,(7,11),4,false,true⟩,⟨7,12,(10,14),3,false,false⟩,⟨7,14,(8,10),1,false,true⟩,⟨7,12,(9,15),2,false,false⟩,⟨0,7,(9,13),3,true,false⟩,⟨3,14,(0,12),3,true,true⟩,⟨7,14,(10,12),3,false,true⟩,⟨3,14,(1,11),2,true,true⟩,⟨7,14,(11,13),4,false,true⟩,⟨3,14,(6,12),3,false,true⟩,⟨7,14,(11,15),4,false,false⟩,⟨7,14,(2,14),5,true,false⟩,⟨3,12,(0,2),1,true,false⟩,⟨7,12,(1,7),0,false,false⟩,⟨7,12,(3,11),4,true,true⟩,⟨3,14,(2,4),1,false,false⟩,⟨3,14,(3,9),0,false,true⟩,⟨0,7,(5,13),3,true,true⟩,⟨0,7,(5,7),5,false,false⟩,⟨7,12,(0,6),1,true,false⟩,⟨3,14,(2,10),1,true,true⟩,⟨7,12,(6,8),1,true,true⟩,⟨3,14,(7,13),4,false,true⟩,⟨7,14,(1,9),2,false,false⟩,⟨7,14,(7,9),0,false,true⟩,⟨7,14,(2,8),1,false,false⟩,⟨3,12,(6,14),3,false,false⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,4,7,9,11],[⟨0,9,(0,14),0,false,false⟩,⟨4,11,(5,15),1,false,false⟩,⟨0,7,(1,3),1,false,true⟩,⟨4,9,(2,12),2,true,false⟩,⟨4,7,(1,5),3,true,true⟩,⟨0,9,(4,8),4,false,true⟩,⟨4,11,(1,13),3,true,false⟩,⟨4,11,(0,4),0,false,false⟩,⟨0,11,(1,15),1,false,false⟩,⟨4,11,(0,10),4,true,true⟩,⟨4,9,(3,5),1,true,true⟩,⟨4,9,(4,14),0,false,false⟩,⟨4,11,(3,7),1,true,true⟩,⟨4,7,(6,10),2,false,false⟩,⟨4,11,(3,15),1,true,false⟩,⟨4,9,(2,6),2,true,true⟩,⟨4,11,(4,6),0,false,true⟩,⟨4,7,(5,11),1,false,false⟩,⟨0,9,(5,9),5,false,false⟩,⟨4,11,(8,12),4,false,false⟩,⟨4,9,(7,11),3,false,false⟩,⟨0,7,(10,14),2,true,false⟩,⟨4,11,(8,10),4,false,true⟩,⟨4,9,(9,15),5,true,false⟩,⟨0,11,(9,13),3,true,true⟩,⟨4,11,(0,12),4,true,false⟩,⟨0,11,(10,12),4,true,true⟩,⟨4,9,(1,11),3,true,false⟩,⟨0,9,(11,13),3,true,false⟩,⟨4,9,(6,12),2,false,false⟩,⟨4,11,(11,15),5,true,false⟩,⟨4,11,(2,14),2,true,false⟩,⟨0,7,(0,2),0,false,true⟩,⟨4,9,(1,7),3,true,true⟩,⟨4,7,(3,11),1,true,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨0,11,(3,9),3,false,true⟩,⟨4,9,(5,13),1,false,false⟩,⟨4,11,(5,7),1,false,true⟩,⟨4,7,(0,6),4,true,true⟩,⟨4,7,(2,10),2,true,false⟩,⟨4,11,(6,8),2,false,true⟩,⟨4,11,(7,13),3,false,false⟩,⟨4,11,(1,9),3,true,true⟩,⟨4,11,(7,9),3,false,true⟩,⟨4,11,(2,8),2,true,true⟩,⟨4,11,(6,14),2,false,false⟩,⟨4,11,(9,11),5,false,false⟩,⟨0,11,(4,10),4,false,true⟩,⟨4,9,(0,8),4,true,true⟩,⟨0,9,(12,14),2,true,false⟩,⟨4,9,(3,13),1,true,false⟩,⟨4,7,(7,15),5,true,false⟩,⟨0,9,(13,15),1,true,false⟩,⟨0,11,(8,14),2,true,true⟩,⟨4,7,(4,12),0,false,false⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,4,7,9,12],[⟨4,12,(0,13),4,true,false⟩,⟨4,12,(1,4),0,false,false⟩,⟨4,12,(2,15),2,true,false⟩,⟨4,12,(4,7),0,false,true⟩,⟨4,12,(6,9),2,false,true⟩,⟨0,9,(0,14),0,false,false⟩,⟨7,12,(5,15),2,true,false⟩,⟨0,7,(1,3),1,false,true⟩,⟨7,12,(2,12),5,true,false⟩,⟨4,7,(1,5),3,true,true⟩,⟨0,9,(4,8),4,false,true⟩,⟨0,9,(1,13),1,false,false⟩,⟨0,9,(0,4),0,false,true⟩,⟨4,12,(1,14),3,true,false⟩,⟨4,12,(0,5),1,false,false⟩,⟨4,9,(3,5),1,true,true⟩,⟨7,12,(4,14),3,true,false⟩,⟨0,9,(3,7),3,false,true⟩,⟨9,12,(6,10),3,true,true⟩,⟨0,7,(3,15),1,true,true⟩,⟨4,9,(2,6),2,true,true⟩,⟨0,7,(4,6),4,false,true⟩,⟨9,12,(5,11),4,true,true⟩,⟨7,12,(5,9),2,true,true⟩,⟨0,9,(8,12),4,true,true⟩,⟨4,9,(7,11),3,false,false⟩,⟨7,12,(10,14),3,false,false⟩,⟨4,9,(8,10),4,false,false⟩,⟨7,12,(9,15),2,false,false⟩,⟨0,7,(9,13),3,true,false⟩,⟨0,7,(0,12),0,false,false⟩,⟨0,9,(10,12),4,true,false⟩,⟨4,9,(1,11),3,true,false⟩,⟨7,12,(11,13),4,false,false⟩,⟨4,9,(6,12),2,false,false⟩,⟨4,12,(12,15),5,true,false⟩,⟨7,9,(8,13),1,false,false⟩,⟨0,7,(0,2),0,false,true⟩,⟨7,12,(1,7),0,false,false⟩,⟨7,12,(3,11),4,true,true⟩,⟨0,7,(2,4),2,false,true⟩,⟨0,7,(3,9),3,false,false⟩,⟨9,12,(5,13),4,true,false⟩,⟨0,7,(5,7),5,false,false⟩,⟨7,12,(0,6),1,true,false⟩,⟨4,7,(2,10),2,true,false⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,4,8,11,13],[⟨0,8,(0,13),0,false,false⟩,⟨0,8,(1,4),1,false,true⟩,⟨0,8,(4,7),4,false,true⟩,⟨4,13,(0,14),4,true,false⟩,⟨8,13,(5,15),3,true,false⟩,⟨4,13,(1,5),1,false,false⟩,⟨4,13,(4,8),0,false,true⟩,⟨4,11,(1,13),3,true,false⟩,⟨4,11,(0,4),0,false,false⟩,⟨4,13,(1,15),3,true,false⟩,⟨8,13,(0,10),2,false,false⟩,⟨0,8,(3,6),3,false,true⟩,⟨0,8,(4,15),1,true,true⟩,⟨4,11,(3,7),1,true,true⟩,⟨8,13,(6,10),2,true,true⟩,⟨4,11,(4,6),0,false,true⟩,⟨8,13,(5,11),3,true,true⟩,⟨0,8,(5,8),5,false,false⟩,⟨4,8,(1,6),3,true,true⟩,⟨8,11,(5,9),3,true,true⟩,⟨4,13,(8,12),4,false,true⟩,⟨4,13,(7,11),3,false,true⟩,⟨8,11,(10,14),2,false,false⟩,⟨4,11,(8,10),4,false,true⟩,⟨8,11,(9,15),1,false,false⟩,⟨4,13,(9,13),5,false,false⟩,⟨4,13,(0,12),4,true,true⟩,⟨0,11,(10,12),4,true,true⟩,⟨4,13,(1,11),3,true,true⟩,⟨0,8,(10,13),3,true,false⟩,⟨4,8,(6,11),2,false,false⟩,⟨8,13,(11,15),3,false,false⟩,⟨4,11,(2,14),2,true,false⟩,⟨4,13,(0,2),2,true,false⟩,⟨8,13,(1,7),1,true,false⟩,⟨8,11,(3,11),5,true,false⟩,⟨0,8,(0,3),0,false,true⟩,⟨0,4,(2,7),2,false,false⟩,⟨11,13,(1,12),1,false,false⟩,⟨4,13,(2,4),0,false,false⟩,⟨4,13,(3,9),1,true,true⟩,⟨8,11,(5,13),3,true,false⟩,⟨4,11,(5,7),1,false,true⟩,⟨8,13,(0,6),2,true,false⟩,⟨4,13,(2,10),2,true,true⟩,⟨4,11,(6,8),2,false,true⟩,⟨4,11,(7,13),3,false,false⟩,⟨8,13,(1,9),1,false,false⟩,⟨8,13,(7,9),1,true,true⟩,⟨8,13,(2,8),0,false,false⟩,⟨8,11,(6,14),2,true,false⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,4,9,11,13],[⟨4,13,(0,14),4,true,false⟩,⟨4,11,(5,15),1,false,false⟩,⟨4,13,(1,3),1,true,false⟩,⟨4,9,(2,12),2,true,false⟩,⟨4,13,(1,5),1,false,false⟩,⟨4,13,(4,8),0,false,true⟩,⟨4,11,(1,13),3,true,false⟩,⟨4,11,(0,4),0,false,false⟩,⟨4,13,(1,15),3,true,false⟩,⟨4,11,(0,10),4,true,true⟩,⟨4,9,(3,5),1,true,true⟩,⟨4,9,(4,14),0,false,false⟩,⟨4,11,(3,7),1,true,true⟩,⟨4,13,(6,10),2,false,true⟩,⟨4,11,(3,15),1,true,false⟩,⟨4,9,(2,6),2,true,true⟩,⟨4,11,(4,6),0,false,true⟩,⟨0,11,(5,11),5,false,false⟩,⟨4,13,(5,9),1,false,true⟩,⟨4,13,(8,12),4,false,true⟩,⟨4,13,(7,11),3,false,true⟩,⟨0,13,(10,14),2,true,true⟩,⟨4,11,(8,10),4,false,true⟩,⟨4,9,(9,15),5,true,false⟩,⟨4,13,(9,13),5,false,false⟩,⟨4,13,(0,12),4,true,true⟩,⟨0,11,(10,12),4,true,true⟩,⟨4,13,(1,11),3,true,true⟩,⟨0,9,(11,13),3,true,false⟩,⟨4,9,(6,12),2,false,false⟩,⟨4,11,(11,15),5,true,false⟩,⟨4,11,(2,14),2,true,false⟩,⟨4,13,(0,2),2,true,false⟩,⟨4,9,(1,7),3,true,true⟩,⟨0,13,(3,11),3,false,true⟩,⟨4,13,(2,4),0,false,false⟩,⟨4,13,(3,9),1,true,true⟩,⟨4,9,(5,13),1,false,false⟩,⟨4,11,(5,7),1,false,true⟩,⟨4,13,(0,6),2,false,false⟩,⟨4,13,(2,10),2,true,true⟩,⟨4,11,(6,8),2,false,true⟩,⟨4,11,(7,13),3,false,false⟩,⟨4,11,(1,9),3,true,true⟩,⟨4,11,(7,9),3,false,true⟩,⟨4,11,(2,8),2,true,true⟩,⟨4,11,(6,14),2,false,false⟩,⟨4,11,(9,11),5,false,false⟩,⟨0,11,(4,10),4,false,true⟩,⟨4,9,(0,8),4,true,true⟩,⟨0,9,(12,14),2,true,false⟩,⟨4,9,(3,13),1,true,false⟩,⟨4,13,(7,15),3,false,false⟩,⟨4,13,(13,15),5,true,false⟩,⟨4,13,(8,14),4,false,false⟩,⟨0,13,(4,12),4,false,true⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,5,7,9,12],[⟨0,12,(2,15),2,false,false⟩,⟨0,9,(0,14),0,false,false⟩,⟨7,12,(5,15),2,true,false⟩,⟨0,7,(1,3),1,false,true⟩,⟨7,12,(2,12),5,true,false⟩,⟨5,12,(1,5),0,false,false⟩,⟨5,12,(4,8),1,true,true⟩,⟨5,12,(1,13),4,true,false⟩,⟨5,12,(0,4),1,true,false⟩,⟨0,5,(1,15),1,true,true⟩,⟨9,12,(0,10),1,false,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨7,12,(4,14),3,true,false⟩,⟨0,9,(3,7),3,false,true⟩,⟨9,12,(6,10),3,true,true⟩,⟨5,12,(3,15),2,true,false⟩,⟨0,9,(2,6),2,false,true⟩,⟨0,7,(4,6),4,false,true⟩,⟨9,12,(5,11),4,true,true⟩,⟨7,12,(5,9),2,true,true⟩,⟨0,9,(8,12),4,true,true⟩,⟨0,7,(7,11),5,true,false⟩,⟨7,12,(10,14),3,false,false⟩,⟨5,12,(8,10),3,false,true⟩,⟨7,12,(9,15),2,false,false⟩,⟨5,12,(9,13),4,false,false⟩,⟨5,12,(0,12),5,true,false⟩,⟨5,12,(10,12),5,false,false⟩,⟨5,12,(1,11),4,true,true⟩,⟨0,12,(10,13),3,true,true⟩,⟨5,7,(6,11),1,false,false⟩,⟨7,12,(11,13),4,false,false⟩,⟨0,7,(6,12),4,true,true⟩,⟨9,12,(11,15),2,false,false⟩,⟨5,12,(2,14),3,true,false⟩,⟨0,7,(0,2),0,false,true⟩,⟨7,12,(1,7),0,false,false⟩,⟨7,12,(3,11),4,true,true⟩,⟨0,7,(2,4),2,false,true⟩,⟨5,12,(3,9),2,true,true⟩,⟨9,12,(5,13),4,true,false⟩,⟨5,12,(5,7),0,false,true⟩,⟨7,12,(0,6),1,true,false⟩,⟨5,12,(2,10),3,true,true⟩,⟨7,12,(6,8),1,true,true⟩,⟨0,9,(7,13),3,true,true⟩,⟨9,12,(1,9),0,false,false⟩,⟨5,12,(7,9),2,false,true⟩,⟨0,5,(2,8),2,false,false⟩,⟨9,12,(6,14),3,true,false⟩,⟨5,12,(9,11),4,false,true⟩,⟨7,12,(4,10),3,true,true⟩,⟨9,12,(0,8),1,true,false⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,5,7,9,14],[⟨5,14,(0,14),5,true,false⟩,⟨9,14,(5,15),4,true,false⟩,⟨5,14,(1,3),2,true,false⟩,⟨5,14,(2,12),3,true,true⟩,⟨7,14,(1,5),2,true,false⟩,⟨0,9,(4,8),4,false,true⟩,⟨5,14,(1,13),4,true,true⟩,⟨7,14,(0,4),3,true,false⟩,⟨5,14,(1,15),4,true,false⟩,⟨7,14,(0,10),3,false,false⟩,⟨5,14,(3,5),0,false,false⟩,⟨9,14,(4,14),5,true,false⟩,⟨5,9,(3,6),2,true,true⟩,⟨0,14,(4,15),4,false,false⟩,⟨7,14,(3,7),0,false,false⟩,⟨7,14,(6,10),1,true,true⟩,⟨7,14,(3,15),4,true,false⟩,⟨7,14,(2,6),1,true,false⟩,⟨0,7,(4,6),4,false,true⟩,⟨7,14,(5,11),2,true,true⟩,⟨5,14,(5,9),0,false,true⟩,⟨5,14,(8,12),3,false,true⟩,⟨9,14,(7,11),2,true,true⟩,⟨5,14,(10,14),5,false,false⟩,⟨9,14,(8,10),1,true,true⟩,⟨5,14,(9,15),4,false,false⟩,⟨5,9,(8,11),3,false,false⟩,⟨0,14,(10,15),1,true,true⟩,⟨5,14,(9,13),4,false,true⟩,⟨9,14,(0,12),3,false,false⟩,⟨7,14,(10,12),3,false,true⟩,⟨9,14,(1,11),2,false,false⟩,⟨7,14,(11,13),4,false,true⟩,⟨9,14,(6,12),3,true,true⟩,⟨7,14,(11,15),4,false,false⟩,⟨7,14,(2,14),5,true,false⟩,⟨5,14,(0,2),3,true,false⟩,⟨9,14,(1,7),2,true,false⟩,⟨5,14,(3,11),2,true,true⟩,⟨5,14,(2,4),1,true,false⟩,⟨9,14,(3,9),0,false,false⟩,⟨9,14,(5,13),4,true,true⟩,⟨0,7,(5,7),5,false,false⟩,⟨9,14,(0,6),3,true,false⟩,⟨9,14,(2,10),1,false,false⟩,⟨7,14,(7,9),0,false,true⟩,⟨9,14,(2,8),1,true,false⟩,⟨0,9,(6,14),2,true,true⟩,⟨7,14,(9,11),2,false,true⟩,⟨5,14,(4,10),1,true,true⟩,⟨5,14,(0,8),3,false,false⟩,⟨9,14,(13,15),4,false,false⟩,⟨0,5,(8,14),2,true,false⟩,⟨7,14,(4,12),3,true,true⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,5,7,12,14],[⟨0,12,(2,15),2,false,false⟩,⟨5,14,(0,14),5,true,false⟩,⟨7,12,(5,15),2,true,false⟩,⟨5,14,(1,3),2,true,false⟩,⟨7,12,(2,12),5,true,false⟩,⟨7,14,(1,5),2,true,false⟩,⟨5,12,(4,8),1,true,true⟩,⟨5,14,(1,13),4,true,true⟩,⟨7,14,(0,4),3,true,false⟩,⟨5,14,(1,15),4,true,false⟩,⟨7,14,(0,10),3,false,false⟩,⟨5,14,(3,5),0,false,false⟩,⟨7,12,(4,14),3,true,false⟩,⟨7,14,(3,7),0,false,false⟩,⟨7,14,(6,10),1,true,true⟩,⟨7,14,(3,15),4,true,false⟩,⟨7,14,(2,6),1,true,false⟩,⟨0,7,(4,6),4,false,true⟩,⟨7,14,(5,11),2,true,true⟩,⟨7,12,(5,9),2,true,true⟩,⟨5,14,(8,12),3,false,true⟩,⟨5,14,(7,11),2,false,true⟩,⟨7,12,(10,14),3,false,false⟩,⟨7,14,(8,10),1,false,true⟩,⟨7,12,(9,15),2,false,false⟩,⟨5,14,(9,13),4,false,true⟩,⟨5,12,(0,12),5,true,false⟩,⟨7,14,(10,12),3,false,true⟩,⟨5,12,(1,11),4,true,true⟩,⟨0,12,(10,13),3,true,true⟩,⟨5,7,(6,11),1,false,false⟩,⟨7,14,(11,13),4,false,true⟩,⟨0,7,(6,12),4,true,true⟩,⟨7,14,(11,15),4,false,false⟩,⟨7,14,(2,14),5,true,false⟩,⟨5,14,(0,2),3,true,false⟩,⟨7,12,(1,7),0,false,false⟩,⟨7,12,(3,11),4,true,true⟩,⟨5,14,(2,4),1,true,false⟩,⟨5,12,(3,9),2,true,true⟩,⟨0,7,(5,13),3,true,true⟩,⟨5,12,(5,7),0,false,true⟩,⟨7,12,(0,6),1,true,false⟩,⟨5,12,(2,10),3,true,true⟩,⟨7,12,(6,8),1,true,true⟩,⟨0,5,(7,13),3,true,false⟩,⟨7,14,(1,9),2,false,false⟩,⟨7,14,(9,11),2,false,true⟩,⟨7,12,(4,10),3,true,true⟩,⟨7,12,(0,8),1,false,false⟩,⟨7,14,(12,14),5,false,false⟩,⟨7,14,(3,13),4,true,true⟩,⟨5,12,(7,15),2,false,false⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,5,9,12,14],[⟨0,12,(2,15),2,false,false⟩,⟨5,14,(0,14),5,true,false⟩,⟨9,14,(5,15),4,true,false⟩,⟨5,14,(1,3),2,true,false⟩,⟨5,14,(2,12),3,true,true⟩,⟨5,12,(1,5),0,false,false⟩,⟨5,12,(4,8),1,true,true⟩,⟨5,14,(1,13),4,true,true⟩,⟨5,12,(0,4),1,true,false⟩,⟨5,14,(1,15),4,true,false⟩,⟨9,12,(0,10),1,false,false⟩,⟨5,14,(3,5),0,false,false⟩,⟨9,14,(4,14),5,true,false⟩,⟨5,9,(3,6),2,true,true⟩,⟨0,14,(4,15),4,false,false⟩,⟨0,9,(3,7),3,false,true⟩,⟨9,12,(6,10),3,true,true⟩,⟨5,12,(3,15),2,true,false⟩,⟨5,14,(2,6),1,false,false⟩,⟨0,5,(4,6),4,false,false⟩,⟨9,12,(5,11),4,true,true⟩,⟨5,14,(5,9),0,false,true⟩,⟨5,14,(8,12),3,false,true⟩,⟨9,14,(7,11),2,true,true⟩,⟨5,14,(10,14),5,false,false⟩,⟨9,14,(8,10),1,true,true⟩,⟨5,14,(9,15),4,false,false⟩,⟨5,9,(8,11),3,false,false⟩,⟨0,14,(10,15),1,true,true⟩,⟨5,14,(9,13),4,false,true⟩,⟨9,14,(0,12),3,false,false⟩,⟨5,12,(10,12),5,false,false⟩,⟨9,14,(1,11),2,false,false⟩,⟨0,9,(11,13),3,true,false⟩,⟨9,14,(6,12),3,true,true⟩,⟨9,12,(11,15),2,false,false⟩,⟨5,12,(2,14),3,true,false⟩,⟨5,14,(0,2),3,true,false⟩,⟨9,14,(1,7),2,true,false⟩,⟨5,14,(3,11),2,true,true⟩,⟨5,14,(2,4),1,true,false⟩,⟨9,14,(3,9),0,false,false⟩,⟨9,14,(5,13),4,true,true⟩,⟨5,12,(5,7),0,false,true⟩,⟨9,14,(0,6),3,true,false⟩,⟨9,14,(2,10),1,false,false⟩,⟨5,12,(6,8),1,false,true⟩,⟨0,9,(7,13),3,true,true⟩,⟨9,12,(1,9),0,false,false⟩,⟨5,12,(7,9),2,false,true⟩,⟨9,14,(2,8),1,true,false⟩,⟨9,12,(6,14),3,true,false⟩],by constructor <;> decide +kernel⟩,
  .unique ⟨p28,cover28,check28⟩,
  .unique ⟨p29,cover29,check29⟩,
]
private theorem allProfiles : C8FastRimProfiles.normalized 16 5=cells.map profile := by decide +kernel

theorem bound16At5 {n : Nat} (G : Graph n) (f : Fin 16 → Fin n) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast 17) (avoid : ¬ContainsExact G 8) (x : Fin n)
    (away : ∀ i,x≠f i) (hits : 5≤G.neighbourCountOn f x) : (G.induced f).edgeCount≤32 :=
  actual G f (by decide) once rim longest avoid x away (by decide) hits
    sharedRows16 sharedCheck16 cells (allProfiles ▸ List.Subset.refl _)

#print axioms bound16At5
end Erdos556External.C8MixedRimCover
