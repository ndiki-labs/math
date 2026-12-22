module
import all C8MixedRimCover
import all C8SharedRim17

/-! Christian Hissibini, private. Checked attachment certificate schedule. -/
namespace Erdos556External.C8MixedRimCover
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def p0 : List (Fin 17) := [0,2,4,7,9]
private def cover0 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨0,7,(0,2),0,false,true⟩,⟨2,7,(0,4),2,true,true⟩,⟨4,7,(0,6),4,true,true⟩,⟨4,9,(0,8),4,true,true⟩,⟨0,4,(0,9),0,false,false⟩,⟨2,9,(0,12),2,true,false⟩,⟨0,9,(0,14),0,false,false⟩,⟨2,7,(1,3),1,true,true⟩,⟨4,7,(1,5),3,true,true⟩,⟨0,2,(1,6),1,false,false⟩,⟨4,9,(1,7),3,true,true⟩,⟨4,7,(1,9),3,true,false⟩,⟨2,9,(1,13),1,true,false⟩,⟨0,4,(1,15),2,true,true⟩,⟨2,9,(2,4),0,false,true⟩,⟨4,9,(2,6),2,true,true⟩,⟨0,4,(2,7),2,false,false⟩,⟨4,7,(2,10),2,true,false⟩,⟨2,9,(2,14),0,false,false⟩,⟨4,9,(3,5),1,true,true⟩,⟨0,4,(3,6),3,false,false⟩,⟨0,9,(3,7),3,false,true⟩,⟨7,9,(3,8),4,true,true⟩,⟨0,7,(3,9),3,false,false⟩,⟨4,7,(3,11),1,true,false⟩,⟨2,4,(3,15),4,true,true⟩,⟨0,7,(3,16),1,true,true⟩,⟨2,9,(4,6),2,false,true⟩,⟨0,9,(4,8),4,false,true⟩,⟨2,7,(4,10),2,false,false⟩,⟨4,7,(4,12),0,false,false⟩,⟨0,7,(4,15),2,true,true⟩,⟨2,9,(5,7),3,false,true⟩,⟨2,7,(5,9),3,false,false⟩,⟨4,7,(5,11),1,false,false⟩,⟨4,9,(5,13),1,false,false⟩,⟨0,7,(5,14),3,true,true⟩,⟨2,7,(5,16),3,true,true⟩,⟨2,9,(6,8),4,false,true⟩,⟨4,7,(6,10),2,false,false⟩,⟨4,9,(6,12),2,false,false⟩,⟨0,4,(6,14),3,true,false⟩,⟨2,7,(6,15),4,true,true⟩,⟨2,9,(7,9),5,false,false⟩,⟨4,9,(7,11),3,false,false⟩,⟨0,7,(7,12),5,true,false⟩,⟨0,4,(7,15),2,true,false⟩,⟨4,7,(7,16),5,true,false⟩,⟨4,9,(8,10),4,false,false⟩,⟨7,9,(8,13),1,false,false⟩,⟨0,4,(8,16),1,true,false⟩,⟨0,9,(9,12),5,true,false⟩,⟨2,9,(9,14),5,true,false⟩,⟨0,9,(10,13),4,true,false⟩,⟨2,9,(10,15),4,true,false⟩,⟨0,9,(11,14),3,true,false⟩,⟨2,9,(11,16),3,true,false⟩,⟨0,9,(12,15),2,true,false⟩,⟨0,9,(13,16),1,true,false⟩],[
  ([(0,3)],[]),
  ([(2,16)],[]),
  ([(2,8)],[]),
  ([(9,11),(10,16)],[.inl ((9,11),(10,16),C8RimCover.word 9 10 16 15 14 13 12 11)]),
  ([(8,12),(11,15)],[.inl ((8,12),(11,15),C8RimCover.word 8 9 10 11 15 14 13 12)]),
  ([(1,14)],[]),
  ([(1,4),(1,10)],[.inl ((1,4),(1,10),C8RimCover.word 4 5 6 7 8 9 10 1)]),
  ([(10,12),(0,11)],[.inl ((10,12),(0,11),C8RimCover.word 10 11 0 16 15 14 13 12)]),
  ([(2,15),(12,16)],[.inl ((2,15),(12,16),C8RimCover.word 12 13 14 15 2 1 0 16)]),
  ([(9,13)],[]),
  ([(0,13),(10,14)],[.inl ((0,13),(10,14),C8RimCover.word 10 11 12 13 0 16 15 14)]),
  ([(11,13),(1,12)],[.inl ((11,13),(1,12),C8RimCover.word 11 12 1 0 16 15 14 13)]),
  ([(5,10),(2,13)],[.inl ((5,10),(2,13),C8RimCover.word 2 3 4 5 10 11 12 13)]),
  ([(6,11),(3,14)],[.inl ((6,11),(3,14),C8RimCover.word 3 4 5 6 11 12 13 14)]),
  ([(2,5),(2,11)],[.inl ((2,5),(2,11),C8RimCover.word 5 6 7 8 9 10 11 2)]),
  ([(1,16),(4,13)],[.inl ((1,16),(4,13),C8RimCover.word 1 2 3 4 13 14 15 16)]),
  ([(5,8),(3,12)],[.inl ((5,8),(3,12),C8RimCover.word 3 4 5 8 9 10 11 12)]),
  ([(7,10)],[]),
  ([(6,9)],[]),
  ([(0,15)],[]),
  ([(4,7),(0,5)],[.inl ((4,7),(0,5),C8RimCover.word 0 1 2 3 4 7 6 5)]),
  ([(8,11),(4,9)],[.inl ((8,11),(4,9),C8RimCover.word 4 5 6 7 8 11 10 9)]),
  ([(13,15),(8,14)],[.inl ((13,15),(8,14),C8RimCover.word 8 9 10 11 12 13 15 14)]),
  ([(12,14),(7,13)],[.inl ((12,14),(7,13),C8RimCover.word 7 8 9 10 11 12 14 13)]),
  ([(14,16),(9,15)],[.inl ((14,16),(9,15),C8RimCover.word 9 10 11 12 13 14 16 15)]),
  ([(4,16)],[]),
]⟩
private theorem check0 : C8AdaptiveRimCover.Checked p0 cover0 43 := by
  constructor <;> decide +kernel

private def p1 : List (Fin 17) := [0,2,4,7,12]
private def cover1 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨2,12,(0,2),0,false,false⟩,⟨4,12,(0,4),0,false,false⟩,⟨4,7,(0,6),4,true,true⟩,⟨4,7,(0,8),4,true,false⟩,⟨2,12,(0,9),2,true,true⟩,⟨4,12,(0,11),4,true,true⟩,⟨0,7,(0,12),0,false,false⟩,⟨4,12,(0,13),4,true,false⟩,⟨2,12,(0,15),2,true,false⟩,⟨2,7,(1,3),1,true,true⟩,⟨4,7,(1,5),3,true,true⟩,⟨0,2,(1,6),1,false,false⟩,⟨4,7,(1,9),3,true,false⟩,⟨4,12,(1,10),3,true,true⟩,⟨0,2,(1,13),4,true,true⟩,⟨4,12,(1,14),3,true,false⟩,⟨0,4,(1,15),2,true,true⟩,⟨2,12,(1,16),1,true,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨2,12,(2,7),0,false,true⟩,⟨4,7,(2,10),2,true,false⟩,⟨0,4,(2,14),3,true,true⟩,⟨4,12,(2,15),2,true,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨0,4,(3,6),3,false,false⟩,⟨4,12,(3,8),1,true,true⟩,⟨0,7,(3,9),3,false,false⟩,⟨7,12,(3,11),4,true,true⟩,⟨0,12,(3,14),3,false,false⟩,⟨2,4,(3,15),4,true,true⟩,⟨4,12,(3,16),1,true,false⟩,⟨0,7,(4,6),4,false,true⟩,⟨4,12,(4,7),0,false,true⟩,⟨0,7,(4,8),4,false,false⟩,⟨2,12,(4,9),2,false,true⟩,⟨7,12,(4,10),3,true,true⟩,⟨4,7,(4,12),0,false,false⟩,⟨0,12,(4,13),4,false,false⟩,⟨2,12,(4,15),2,false,false⟩,⟨0,7,(5,7),5,false,false⟩,⟨4,12,(5,8),1,false,true⟩,⟨7,12,(5,9),2,true,true⟩,⟨2,12,(5,10),3,false,true⟩,⟨4,7,(5,11),1,false,false⟩,⟨0,4,(5,13),4,true,false⟩,⟨2,12,(5,14),3,false,false⟩,⟨4,12,(5,16),1,false,false⟩,⟨7,12,(6,8),1,true,true⟩,⟨4,12,(6,9),2,false,true⟩,⟨4,7,(6,10),2,false,false⟩,⟨2,12,(6,11),4,false,true⟩,⟨0,4,(6,14),3,true,false⟩,⟨4,12,(6,15),2,false,false⟩,⟨4,12,(7,10),3,false,true⟩,⟨2,12,(7,12),5,false,false⟩,⟨0,4,(7,15),2,true,false⟩,⟨4,7,(7,16),5,true,false⟩,⟨4,12,(8,11),4,false,true⟩,⟨4,12,(8,13),4,false,false⟩,⟨7,12,(8,16),1,false,false⟩,⟨4,12,(9,12),5,false,false⟩,⟨0,7,(9,14),3,true,false⟩,⟨7,12,(9,15),2,false,false⟩,⟨7,12,(10,14),3,false,false⟩,⟨0,7,(10,15),2,true,false⟩,⟨2,12,(10,16),3,true,true⟩,⟨7,12,(11,13),4,false,false⟩,⟨2,12,(11,15),4,true,true⟩,⟨0,7,(11,16),1,true,false⟩,⟨2,12,(12,14),5,true,false⟩,⟨4,12,(12,16),5,true,false⟩,⟨2,12,(13,15),4,true,false⟩,⟨2,12,(14,16),3,true,false⟩],[
  ([(4,16),(7,13)],[.inl ((4,16),(7,13),C8RimCover.word 4 5 6 7 13 14 15 16)]),
  ([(8,14),(0,5)],[.inl ((8,14),(0,5),C8RimCover.word 5 6 7 8 14 15 16 0)]),
  ([(7,9),(2,8)],[.inl ((7,9),(2,8),C8RimCover.word 2 3 4 5 6 7 9 8)]),
  ([(2,11),(2,5)],[.inl ((2,11),(2,5),C8RimCover.word 5 6 7 8 9 10 11 2)]),
  ([(8,10)],[]),
  ([(10,12)],[]),
  ([(3,12)],[]),
  ([(2,16)],[]),
  ([(11,14)],[]),
  ([(3,7)],[]),
  ([(8,12)],[]),
  ([(2,13)],[]),
  ([(1,7)],[]),
  ([(2,6)],[]),
  ([(12,15)],[]),
  ([(6,12)],[]),
  ([(10,13)],[]),
  ([(1,4)],[]),
  ([(9,11)],[]),
  ([(13,16)],[]),
  ([(7,11)],[]),
  ([(0,3)],[]),
  ([(0,14)],[]),
  ([(9,13)],[]),
  ([(1,12)],[]),
]⟩
private theorem check1 : C8AdaptiveRimCover.Checked p1 cover1 43 := by
  constructor <;> decide +kernel

private def p2 : List (Fin 17) := [0,2,4,7,14]
private def cover2 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨4,14,(0,2),2,true,false⟩,⟨2,14,(0,4),2,false,false⟩,⟨7,14,(0,5),2,true,false⟩,⟨4,14,(0,6),2,false,false⟩,⟨4,7,(0,8),4,true,false⟩,⟨7,14,(0,9),2,false,false⟩,⟨2,14,(0,11),2,true,true⟩,⟨0,7,(0,12),0,false,false⟩,⟨4,14,(0,13),4,true,true⟩,⟨4,14,(0,15),4,true,false⟩,⟨4,14,(1,3),1,true,false⟩,⟨4,14,(1,5),1,false,false⟩,⟨7,14,(1,6),1,true,false⟩,⟨4,7,(1,9),3,true,false⟩,⟨2,14,(1,10),1,true,true⟩,⟨4,14,(1,12),3,true,true⟩,⟨0,2,(1,13),4,true,true⟩,⟨0,4,(1,15),2,true,true⟩,⟨4,14,(1,16),3,true,false⟩,⟨4,14,(2,4),0,false,false⟩,⟨7,14,(2,7),0,false,false⟩,⟨4,7,(2,10),2,true,false⟩,⟨4,14,(2,11),2,true,true⟩,⟨7,14,(2,14),5,true,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨0,4,(3,6),3,false,false⟩,⟨2,4,(3,8),1,false,false⟩,⟨0,7,(3,9),3,false,false⟩,⟨4,7,(3,11),1,true,false⟩,⟨0,14,(3,12),3,false,true⟩,⟨7,14,(3,15),4,true,false⟩,⟨0,14,(3,16),3,false,false⟩,⟨0,7,(4,6),4,false,true⟩,⟨0,7,(4,8),4,false,false⟩,⟨4,14,(4,9),0,false,true⟩,⟨2,7,(4,10),2,false,false⟩,⟨7,14,(4,12),3,true,true⟩,⟨0,14,(4,13),4,false,true⟩,⟨0,14,(4,15),4,false,false⟩,⟨7,14,(4,16),3,true,false⟩,⟨0,7,(5,7),5,false,false⟩,⟨2,7,(5,9),3,false,false⟩,⟨4,14,(5,10),1,false,true⟩,⟨7,14,(5,11),2,true,true⟩,⟨0,4,(5,13),4,true,false⟩,⟨0,14,(5,14),5,false,false⟩,⟨2,14,(5,16),3,false,false⟩,⟨2,7,(6,8),4,false,false⟩,⟨7,14,(6,10),1,true,true⟩,⟨4,14,(6,11),2,false,true⟩,⟨0,4,(6,14),3,true,false⟩,⟨2,14,(6,15),4,false,false⟩,⟨7,14,(7,9),0,false,true⟩,⟨4,14,(7,12),3,false,true⟩,⟨0,4,(7,15),2,true,false⟩,⟨4,14,(7,16),3,false,false⟩,⟨7,14,(8,10),1,false,true⟩,⟨4,14,(8,13),4,false,true⟩,⟨0,4,(8,16),1,true,false⟩,⟨7,14,(9,11),2,false,true⟩,⟨4,14,(9,14),5,false,false⟩,⟨7,14,(10,12),3,false,true⟩,⟨0,7,(10,15),2,true,false⟩,⟨7,14,(10,16),3,false,false⟩,⟨7,14,(11,13),4,false,true⟩,⟨7,14,(11,15),4,false,false⟩,⟨0,7,(11,16),1,true,false⟩,⟨7,14,(12,14),5,false,false⟩,⟨2,14,(12,16),3,true,true⟩,⟨2,14,(13,15),4,true,true⟩,⟨4,14,(14,16),5,true,false⟩],[
  ([(2,5),(0,14),(4,7),(3,14),(2,15)],[.inr ((2,5),(0,14),C8AdaptiveRow.word 7 6 5 2 1 0 14),.inr ((2,5),(4,7),C8AdaptiveRow.word 0 1 2 5 6 7 4),.inr ((2,5),(3,14),C8AdaptiveRow.word 0 1 2 5 4 3 14),.inr ((2,5),(2,15),C8AdaptiveRow.word 0 16 15 2 5 6 7),.inr ((0,14),(4,7),C8AdaptiveRow.word 7 4 3 2 1 0 14),.inr ((0,14),(3,14),C8AdaptiveRow.word 0 14 3 4 5 6 7),.inr ((0,14),(2,15),C8AdaptiveRow.word 4 3 2 15 16 0 14),.inr ((4,7),(3,14),C8AdaptiveRow.word 0 16 15 14 3 4 7),.inr ((4,7),(2,15),C8AdaptiveRow.word 0 16 15 2 3 4 7),.inr ((3,14),(2,15),C8AdaptiveRow.word 0 1 2 15 14 3 4)]),
  ([(2,16),(2,6),(1,7)],[.inr ((2,16),(2,6),C8AdaptiveRow.word 4 5 6 2 16 15 14),.inr ((2,16),(1,7),C8AdaptiveRow.word 4 3 2 16 0 1 7),.inr ((2,6),(1,7),C8AdaptiveRow.word 0 1 7 6 2 3 4)]),
  ([(0,3),(2,13)],[.inr ((0,3),(2,13),C8AdaptiveRow.word 4 3 0 1 2 13 14)]),
  ([(1,4),(2,8)],[.inr ((1,4),(2,8),C8AdaptiveRow.word 0 1 4 3 2 8 7)]),
  ([(7,13),(1,14)],[.inr ((7,13),(1,14),C8AdaptiveRow.word 4 3 2 1 14 13 7)]),
  ([(8,14),(3,7)],[.inr ((8,14),(3,7),C8AdaptiveRow.word 0 1 2 3 7 8 14)]),
  ([(8,12),(10,13),(13,16),(7,10)],[.inr ((8,12),(10,13),C8AdaptiveRow.word 7 8 12 11 10 13 14),.inr ((8,12),(13,16),C8AdaptiveRow.word 7 8 12 13 16 15 14),.inr ((8,12),(7,10),C8AdaptiveRow.word 7 10 9 8 12 13 14),.inr ((10,13),(13,16),C8AdaptiveRow.word 0 16 13 10 9 8 7),.inr ((10,13),(7,10),C8AdaptiveRow.word 0 16 15 14 13 10 7),.inr ((13,16),(7,10),C8AdaptiveRow.word 0 16 13 12 11 10 7)]),
  ([(9,13),(8,11),(5,8),(11,14)],[.inr ((9,13),(8,11),C8AdaptiveRow.word 7 8 11 10 9 13 14),.inr ((9,13),(5,8),C8AdaptiveRow.word 7 6 5 8 9 13 14),.inr ((9,13),(11,14),C8AdaptiveRow.word 7 8 9 13 12 11 14),.inr ((8,11),(5,8),C8AdaptiveRow.word 4 5 8 11 12 13 14),.inr ((8,11),(11,14),C8AdaptiveRow.word 0 16 15 14 11 8 7),.inr ((5,8),(11,14),C8AdaptiveRow.word 4 5 8 9 10 11 14)]),
  ([(6,9),(9,12),(9,15),(7,11)],[.inr ((6,9),(9,12),C8AdaptiveRow.word 4 5 6 9 12 13 14),.inr ((6,9),(9,15),C8AdaptiveRow.word 0 16 15 9 6 5 4),.inr ((6,9),(7,11),C8AdaptiveRow.word 4 5 6 9 10 11 7),.inr ((9,12),(9,15),C8AdaptiveRow.word 0 16 15 9 12 13 14),.inr ((9,12),(7,11),C8AdaptiveRow.word 7 11 10 9 12 13 14),.inl ((9,15),(7,11),C8RimCover.word 7 8 9 15 14 13 12 11)]),
  ([(12,15),(10,14),(6,12)],[.inr ((12,15),(10,14),C8AdaptiveRow.word 0 16 15 12 11 10 14),.inr ((12,15),(6,12),C8AdaptiveRow.word 0 16 15 12 6 5 4),.inl ((10,14),(6,12),C8RimCover.word 6 7 8 9 10 14 13 12)]),
]⟩
private theorem check2 : C8AdaptiveRimCover.Checked p2 cover2 43 := by
  constructor <;> decide +kernel

private def p4 : List (Fin 17) := [0,2,4,9,14]
private def cover4 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨4,14,(0,2),2,true,false⟩,⟨2,14,(0,4),2,false,false⟩,⟨4,14,(0,6),2,false,false⟩,⟨4,9,(0,8),4,true,true⟩,⟨0,14,(0,9),0,false,true⟩,⟨9,14,(0,11),2,false,false⟩,⟨2,9,(0,12),2,true,false⟩,⟨4,14,(0,13),4,true,true⟩,⟨0,9,(0,14),0,false,false⟩,⟨4,14,(0,15),4,true,false⟩,⟨4,14,(1,3),1,true,false⟩,⟨4,14,(1,5),1,false,false⟩,⟨0,2,(1,6),1,false,false⟩,⟨4,9,(1,7),3,true,true⟩,⟨9,14,(1,10),1,false,false⟩,⟨4,14,(1,12),3,true,true⟩,⟨2,9,(1,13),1,true,false⟩,⟨0,4,(1,15),2,true,true⟩,⟨4,14,(1,16),3,true,false⟩,⟨4,14,(2,4),0,false,false⟩,⟨4,9,(2,6),2,true,true⟩,⟨0,4,(2,7),2,false,false⟩,⟨4,14,(2,11),2,true,true⟩,⟨2,9,(2,14),0,false,false⟩,⟨4,9,(3,5),1,true,true⟩,⟨0,4,(3,6),3,false,false⟩,⟨0,9,(3,7),3,false,true⟩,⟨2,4,(3,8),1,false,false⟩,⟨0,9,(3,11),3,false,false⟩,⟨0,14,(3,12),3,false,true⟩,⟨2,4,(3,15),4,true,true⟩,⟨0,14,(3,16),3,false,false⟩,⟨2,9,(4,6),2,false,true⟩,⟨0,9,(4,8),4,false,true⟩,⟨4,14,(4,9),0,false,true⟩,⟨0,9,(4,10),4,false,false⟩,⟨2,9,(4,12),2,false,false⟩,⟨0,14,(4,13),4,false,true⟩,⟨0,14,(4,15),4,false,false⟩,⟨2,9,(5,7),3,false,true⟩,⟨0,9,(5,9),5,false,false⟩,⟨4,14,(5,10),1,false,true⟩,⟨2,9,(5,11),3,false,false⟩,⟨9,14,(5,13),4,true,true⟩,⟨0,14,(5,14),5,false,false⟩,⟨2,14,(5,16),3,false,false⟩,⟨2,9,(6,8),4,false,true⟩,⟨2,9,(6,10),4,false,false⟩,⟨4,14,(6,11),2,false,true⟩,⟨9,14,(6,12),3,true,true⟩,⟨0,4,(6,14),3,true,false⟩,⟨2,14,(6,15),4,false,false⟩,⟨2,9,(7,9),5,false,false⟩,⟨9,14,(7,11),2,true,true⟩,⟨4,14,(7,12),3,false,true⟩,⟨0,4,(7,15),2,true,false⟩,⟨4,14,(7,16),3,false,false⟩,⟨9,14,(8,10),1,true,true⟩,⟨4,14,(8,13),4,false,true⟩,⟨0,4,(8,16),1,true,false⟩,⟨0,9,(9,12),5,true,false⟩,⟨4,14,(9,14),5,false,false⟩,⟨0,9,(10,13),4,true,false⟩,⟨2,9,(10,15),4,true,false⟩,⟨0,14,(10,16),1,true,true⟩,⟨0,9,(11,14),3,true,false⟩,⟨0,14,(11,15),2,true,true⟩,⟨2,9,(11,16),3,true,false⟩,⟨0,9,(12,15),2,true,false⟩,⟨9,14,(12,16),3,false,false⟩,⟨9,14,(13,15),4,false,false⟩,⟨0,9,(13,16),1,true,false⟩,⟨4,14,(14,16),5,true,false⟩],[
  ([(0,5),(7,13)],[.inl ((0,5),(7,13),C8RimCover.word 5 6 7 13 14 15 16 0)]),
  ([(4,16),(8,14)],[.inl ((4,16),(8,14),C8RimCover.word 4 5 6 7 8 14 15 16)]),
  ([(12,14),(2,13)],[.inl ((12,14),(2,13),C8RimCover.word 12 13 2 1 0 16 15 14)]),
  ([(2,16),(2,10)],[.inl ((2,16),(2,10),C8RimCover.word 10 11 12 13 14 15 16 2)]),
  ([(8,12)],[]),
  ([(2,5)],[]),
  ([(6,9)],[]),
  ([(3,14)],[]),
  ([(11,13)],[]),
  ([(5,8)],[]),
  ([(9,11)],[]),
  ([(2,15)],[]),
  ([(9,13)],[]),
  ([(2,8)],[]),
  ([(3,9)],[]),
  ([(7,10)],[]),
  ([(10,14)],[]),
  ([(1,9)],[]),
  ([(1,14)],[]),
  ([(4,7)],[]),
  ([(1,4)],[]),
  ([(0,3)],[]),
  ([(8,11)],[]),
  ([(10,12)],[]),
  ([(9,15)],[]),
]⟩
private theorem check4 : C8AdaptiveRimCover.Checked p4 cover4 43 := by
  constructor <;> decide +kernel

private def p5 : List (Fin 17) := [0,2,4,12,14]
private def cover5 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨4,14,(0,2),2,true,false⟩,⟨4,12,(0,4),0,false,false⟩,⟨4,14,(0,6),2,false,false⟩,⟨2,12,(0,9),2,true,true⟩,⟨4,12,(0,11),4,true,true⟩,⟨4,14,(0,13),4,true,true⟩,⟨4,14,(0,15),4,true,false⟩,⟨4,14,(1,3),1,true,false⟩,⟨4,14,(1,5),1,false,false⟩,⟨0,2,(1,6),1,false,false⟩,⟨4,12,(1,10),3,true,true⟩,⟨4,14,(1,12),3,true,true⟩,⟨12,14,(1,13),1,false,false⟩,⟨4,12,(1,14),3,true,false⟩,⟨0,4,(1,15),2,true,true⟩,⟨4,14,(1,16),3,true,false⟩,⟨4,14,(2,4),0,false,false⟩,⟨2,12,(2,7),0,false,true⟩,⟨4,14,(2,11),2,true,true⟩,⟨0,4,(2,14),3,true,true⟩,⟨4,12,(2,15),2,true,false⟩,⟨0,4,(3,6),3,false,false⟩,⟨4,12,(3,8),1,true,true⟩,⟨0,14,(3,12),3,false,true⟩,⟨0,12,(3,14),3,false,false⟩,⟨2,4,(3,15),4,true,true⟩,⟨4,12,(3,16),1,true,false⟩,⟨4,12,(4,7),0,false,true⟩,⟨4,14,(4,9),0,false,true⟩,⟨0,4,(4,12),5,true,false⟩,⟨0,14,(4,13),4,false,true⟩,⟨2,12,(4,15),2,false,false⟩,⟨4,12,(5,8),1,false,true⟩,⟨4,14,(5,10),1,false,true⟩,⟨0,4,(5,13),4,true,false⟩,⟨2,12,(5,14),3,false,false⟩,⟨4,12,(5,16),1,false,false⟩,⟨4,12,(6,9),2,false,true⟩,⟨4,14,(6,11),2,false,true⟩,⟨0,4,(6,14),3,true,false⟩,⟨4,12,(6,15),2,false,false⟩,⟨4,12,(7,10),3,false,true⟩,⟨4,14,(7,12),3,false,true⟩,⟨0,4,(7,15),2,true,false⟩,⟨4,14,(7,16),3,false,false⟩,⟨4,12,(8,11),4,false,true⟩,⟨12,14,(8,13),4,true,true⟩,⟨0,12,(8,16),1,true,true⟩,⟨4,12,(9,12),5,false,false⟩,⟨4,14,(9,14),5,false,false⟩,⟨0,12,(9,15),2,true,true⟩,⟨0,12,(10,14),3,true,true⟩,⟨2,12,(10,16),3,true,true⟩,⟨0,12,(11,13),4,true,true⟩,⟨2,12,(11,15),4,true,true⟩,⟨2,12,(12,14),5,true,false⟩,⟨4,12,(12,16),5,true,false⟩,⟨2,14,(13,15),4,true,true⟩,⟨4,14,(14,16),5,true,false⟩],[
  ([(2,13)],[]),
  ([(2,5)],[]),
  ([(1,4)],[]),
  ([(10,12),(5,11)],[.inl ((10,12),(5,11),C8RimCover.word 5 6 7 8 9 10 12 11)]),
  ([(9,13),(6,10)],[.inl ((9,13),(6,10),C8RimCover.word 6 7 8 9 13 12 11 10)]),
  ([(3,7)],[]),
  ([(0,3),(3,11)],[.inl ((0,3),(3,11),C8RimCover.word 11 12 13 14 15 16 0 3)]),
  ([(9,11),(4,10)],[.inl ((9,11),(4,10),C8RimCover.word 4 5 6 7 8 9 11 10)]),
  ([(2,6),(5,9)],[.inl ((2,6),(5,9),C8RimCover.word 2 3 4 5 9 8 7 6)]),
  ([(8,12)],[]),
  ([(4,8),(7,11)],[.inl ((4,8),(7,11),C8RimCover.word 4 5 6 7 11 10 9 8)]),
  ([(2,16),(0,12)],[.inl ((2,16),(0,12),C8RimCover.word 0 1 2 16 15 14 13 12)]),
  ([(8,10),(2,10)],[.inl ((8,10),(2,10),C8RimCover.word 2 3 4 5 6 7 8 10)]),
  ([(10,13),(1,9)],[.inl ((10,13),(1,9),C8RimCover.word 9 10 13 14 15 16 0 1)]),
  ([(3,5),(0,8)],[.inl ((3,5),(0,8),C8RimCover.word 0 1 2 3 5 6 7 8)]),
  ([(13,16)],[]),
  ([(4,6)],[]),
  ([(11,14)],[]),
  ([(12,15)],[]),
  ([(5,7),(6,12)],[.inl ((5,7),(6,12),C8RimCover.word 5 6 12 11 10 9 8 7)]),
  ([(0,14),(4,16)],[.inl ((0,14),(4,16),C8RimCover.word 0 1 2 3 4 16 15 14)]),
  ([(3,9),(11,16)],[.inl ((3,9),(11,16),C8RimCover.word 9 10 11 16 0 1 2 3)]),
  ([(7,9),(8,14)],[.inl ((7,9),(8,14),C8RimCover.word 7 8 14 13 12 11 10 9)]),
  ([(2,8),(10,15)],[.inl ((2,8),(10,15),C8RimCover.word 8 9 10 15 16 0 1 2)]),
  ([(1,7),(6,8)],[.inl ((1,7),(6,8),C8RimCover.word 1 2 3 4 5 6 8 7)]),
  ([(0,5),(7,13)],[.inl ((0,5),(7,13),C8RimCover.word 5 6 7 13 14 15 16 0)]),
]⟩
private theorem check5 : C8AdaptiveRimCover.Checked p5 cover5 43 := by
  constructor <;> decide +kernel

private def p6 : List (Fin 17) := [0,2,5,7,9]
private def cover6 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨0,7,(0,2),0,false,true⟩,⟨2,7,(0,4),2,true,true⟩,⟨2,9,(0,6),2,true,true⟩,⟨2,5,(0,8),2,true,false⟩,⟨5,9,(0,9),5,true,false⟩,⟨2,9,(0,12),2,true,false⟩,⟨0,9,(0,14),0,false,false⟩,⟨2,7,(1,3),1,true,true⟩,⟨2,9,(1,5),1,true,true⟩,⟨5,7,(1,6),4,true,true⟩,⟨2,5,(1,9),1,true,false⟩,⟨5,9,(1,10),4,true,false⟩,⟨2,9,(1,13),1,true,false⟩,⟨0,5,(1,16),1,true,true⟩,⟨2,9,(2,4),0,false,true⟩,⟨0,9,(2,6),2,false,true⟩,⟨5,9,(2,7),3,true,true⟩,⟨0,5,(2,8),2,false,false⟩,⟨2,5,(2,10),0,false,false⟩,⟨5,9,(2,11),3,true,false⟩,⟨2,9,(2,14),0,false,false⟩,⟨0,5,(2,15),2,true,true⟩,⟨2,9,(3,5),1,false,true⟩,⟨5,9,(3,6),2,true,true⟩,⟨0,9,(3,7),3,false,true⟩,⟨7,9,(3,8),4,true,true⟩,⟨2,5,(3,9),1,false,false⟩,⟨2,7,(3,11),1,false,false⟩,⟨5,9,(3,12),2,true,false⟩,⟨0,5,(3,14),3,true,true⟩,⟨2,5,(3,16),3,true,true⟩,⟨2,9,(4,6),2,false,true⟩,⟨2,5,(4,8),2,false,false⟩,⟨2,7,(4,10),2,false,false⟩,⟨2,9,(4,12),2,false,false⟩,⟨5,9,(4,13),1,true,false⟩,⟨2,5,(4,15),4,true,true⟩,⟨2,9,(5,7),3,false,true⟩,⟨2,7,(5,9),3,false,false⟩,⟨2,9,(5,11),3,false,false⟩,⟨5,9,(5,14),0,false,false⟩,⟨2,7,(5,16),3,true,true⟩,⟨2,9,(6,8),4,false,true⟩,⟨2,9,(6,10),4,false,false⟩,⟨5,7,(6,11),1,false,false⟩,⟨2,7,(6,15),4,true,true⟩,⟨2,9,(7,9),5,false,false⟩,⟨5,9,(7,12),2,false,false⟩,⟨2,9,(7,16),3,true,true⟩,⟨5,9,(8,11),3,false,false⟩,⟨7,9,(8,13),1,false,false⟩,⟨0,9,(9,12),5,true,false⟩,⟨2,9,(9,14),5,true,false⟩,⟨0,9,(10,13),4,true,false⟩,⟨2,9,(10,15),4,true,false⟩,⟨0,9,(11,14),3,true,false⟩,⟨2,9,(11,16),3,true,false⟩,⟨0,9,(12,15),2,true,false⟩,⟨0,9,(13,16),1,true,false⟩],[
  ([(1,7)],[]),
  ([(6,9)],[]),
  ([(7,10)],[]),
  ([(0,15),(10,16)],[.inl ((0,15),(10,16),C8RimCover.word 10 11 12 13 14 15 0 16)]),
  ([(1,14),(11,15)],[.inl ((1,14),(11,15),C8RimCover.word 11 12 13 14 1 0 16 15)]),
  ([(8,12)],[]),
  ([(5,8),(8,16)],[.inl ((5,8),(8,16),C8RimCover.word 16 0 1 2 3 4 5 8)]),
  ([(14,16),(9,15)],[.inl ((14,16),(9,15),C8RimCover.word 9 10 11 12 13 14 16 15)]),
  ([(0,13),(10,14)],[.inl ((0,13),(10,14),C8RimCover.word 10 11 12 13 0 16 15 14)]),
  ([(7,11)],[]),
  ([(4,7),(7,15)],[.inl ((4,7),(7,15),C8RimCover.word 15 16 0 1 2 3 4 7)]),
  ([(13,15),(8,14)],[.inl ((13,15),(8,14),C8RimCover.word 8 9 10 11 12 13 15 14)]),
  ([(12,16),(9,13)],[.inl ((12,16),(9,13),C8RimCover.word 9 10 11 12 16 15 14 13)]),
  ([(0,3),(5,13)],[.inl ((0,3),(5,13),C8RimCover.word 3 4 5 13 14 15 16 0)]),
  ([(8,10),(6,14)],[.inl ((8,10),(6,14),C8RimCover.word 6 7 8 10 11 12 13 14)]),
  ([(1,4)],[]),
  ([(9,11)],[]),
  ([(2,16)],[]),
  ([(10,12),(0,11)],[.inl ((10,12),(0,11),C8RimCover.word 10 11 0 16 15 14 13 12)]),
  ([(1,15),(0,5)],[.inl ((1,15),(0,5),C8RimCover.word 1 2 3 4 5 0 16 15)]),
  ([(5,10),(1,12)],[.inl ((5,10),(1,12),C8RimCover.word 1 2 3 4 5 10 11 12)]),
  ([(11,13),(6,12)],[.inl ((11,13),(6,12),C8RimCover.word 6 7 8 9 10 11 13 12)]),
  ([(4,16),(7,13)],[.inl ((4,16),(7,13),C8RimCover.word 4 5 6 7 13 14 15 16)]),
  ([(12,14),(2,13)],[.inl ((12,14),(2,13),C8RimCover.word 12 13 2 1 0 16 15 14)]),
  ([(3,15),(2,5)],[.inl ((3,15),(2,5),C8RimCover.word 3 4 5 2 1 0 16 15)]),
  ([(4,9)],[]),
]⟩
private theorem check6 : C8AdaptiveRimCover.Checked p6 cover6 43 := by
  constructor <;> decide +kernel

private def p7 : List (Fin 17) := [0,2,5,7,10]
private def cover7 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨0,7,(0,2),0,false,true⟩,⟨2,7,(0,4),2,true,true⟩,⟨0,10,(0,5),0,false,true⟩,⟨2,5,(0,8),2,true,false⟩,⟨0,7,(0,12),0,false,false⟩,⟨2,10,(0,13),2,true,false⟩,⟨0,10,(0,15),0,false,false⟩,⟨2,7,(1,3),1,true,true⟩,⟨5,7,(1,6),4,true,true⟩,⟨5,10,(1,9),4,true,true⟩,⟨0,2,(1,13),4,true,true⟩,⟨2,10,(1,14),1,true,false⟩,⟨0,5,(1,16),1,true,true⟩,⟨0,7,(2,4),2,false,true⟩,⟨2,10,(2,5),0,false,true⟩,⟨0,10,(2,7),2,false,true⟩,⟨5,10,(2,8),3,true,true⟩,⟨7,10,(2,10),5,true,false⟩,⟨0,10,(2,13),2,false,false⟩,⟨2,10,(2,15),0,false,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨2,10,(3,6),1,false,true⟩,⟨5,10,(3,7),2,true,true⟩,⟨0,10,(3,8),3,false,true⟩,⟨7,10,(3,9),4,true,true⟩,⟨7,10,(3,11),4,true,false⟩,⟨0,10,(3,12),3,false,false⟩,⟨2,10,(3,14),1,false,false⟩,⟨2,5,(3,16),3,true,true⟩,⟨5,10,(4,6),1,true,true⟩,⟨2,10,(4,7),2,false,true⟩,⟨7,10,(4,8),3,true,true⟩,⟨0,10,(4,9),4,false,true⟩,⟨2,7,(4,10),2,false,false⟩,⟨7,10,(4,12),3,true,false⟩,⟨2,10,(4,13),2,false,false⟩,⟨2,5,(4,15),4,true,true⟩,⟨0,7,(5,7),5,false,false⟩,⟨2,10,(5,8),3,false,true⟩,⟨2,7,(5,9),3,false,false⟩,⟨0,10,(5,10),5,false,false⟩,⟨7,10,(5,13),2,true,false⟩,⟨2,5,(5,14),5,true,false⟩,⟨2,7,(5,16),3,true,true⟩,⟨2,7,(6,8),4,false,false⟩,⟨2,10,(6,9),4,false,true⟩,⟨5,7,(6,11),1,false,false⟩,⟨7,10,(6,14),1,true,false⟩,⟨2,7,(6,15),4,true,true⟩,⟨2,10,(7,10),5,false,false⟩,⟨0,7,(7,12),5,true,false⟩,⟨5,10,(7,13),2,false,false⟩,⟨7,10,(7,15),0,false,false⟩,⟨2,5,(7,16),3,true,false⟩,⟨5,10,(8,12),3,false,false⟩,⟨0,7,(8,13),4,true,false⟩,⟨7,10,(8,14),1,false,false⟩,⟨2,10,(8,16),3,true,true⟩,⟨5,10,(9,11),4,false,false⟩,⟨7,10,(9,13),2,false,false⟩,⟨0,7,(9,14),3,true,false⟩,⟨2,10,(9,15),4,true,true⟩,⟨0,10,(10,12),5,true,false⟩,⟨2,10,(10,14),5,true,false⟩,⟨0,7,(10,15),2,true,false⟩,⟨0,10,(11,13),4,true,false⟩,⟨2,10,(11,15),4,true,false⟩,⟨0,7,(11,16),1,true,false⟩,⟨0,10,(12,14),3,true,false⟩,⟨2,10,(12,16),3,true,false⟩,⟨0,10,(13,15),2,true,false⟩,⟨0,10,(14,16),1,true,false⟩],[
  ([(4,16),(6,12)],[.inl ((4,16),(6,12),C8RimCover.word 4 5 6 12 13 14 15 16)]),
  ([(2,14),(12,15)],[.inl ((2,14),(12,15),C8RimCover.word 12 13 14 2 1 0 16 15)]),
  ([(3,15),(13,16)],[.inl ((3,15),(13,16),C8RimCover.word 13 14 15 3 2 1 0 16)]),
  ([(0,9),(0,3)],[.inl ((0,9),(0,3),C8RimCover.word 3 4 5 6 7 8 9 0)]),
  ([(2,11),(8,11)],[.inl ((2,11),(8,11),C8RimCover.word 2 3 4 5 6 7 8 11)]),
  ([(1,10),(1,4)],[.inl ((1,10),(1,4),C8RimCover.word 4 5 6 7 8 9 10 1)]),
  ([(1,5)],[]),
  ([(0,14)],[]),
  ([(2,6)],[]),
  ([(1,12)],[]),
  ([(0,6)],[]),
  ([(1,7)],[]),
  ([(6,10)],[]),
  ([(1,15)],[]),
  ([(5,11)],[]),
  ([(7,9)],[]),
  ([(11,14)],[]),
  ([(9,12)],[]),
  ([(10,16)],[]),
  ([(2,16)],[]),
  ([(8,10)],[]),
  ([(0,11)],[]),
  ([(10,13)],[]),
  ([(7,11)],[]),
]⟩
private theorem check7 : C8AdaptiveRimCover.Checked p7 cover7 43 := by
  constructor <;> decide +kernel

private def p8 : List (Fin 17) := [0,2,5,7,12]
private def cover8 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨2,12,(0,2),0,false,false⟩,⟨2,7,(0,4),2,true,true⟩,⟨5,12,(0,5),0,false,false⟩,⟨2,5,(0,8),2,true,false⟩,⟨2,12,(0,9),2,true,true⟩,⟨5,12,(0,12),5,true,false⟩,⟨2,12,(0,15),2,true,false⟩,⟨2,7,(1,3),1,true,true⟩,⟨5,7,(1,6),4,true,true⟩,⟨2,5,(1,9),1,true,false⟩,⟨5,12,(1,13),4,true,false⟩,⟨2,12,(1,16),1,true,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨2,12,(2,7),0,false,true⟩,⟨0,5,(2,8),2,false,false⟩,⟨5,12,(2,10),3,true,true⟩,⟨5,12,(2,14),3,true,false⟩,⟨0,12,(2,15),2,false,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨0,5,(3,7),3,false,false⟩,⟨2,12,(3,8),1,false,true⟩,⟨5,12,(3,9),2,true,true⟩,⟨7,12,(3,11),4,true,true⟩,⟨0,12,(3,14),3,false,false⟩,⟨5,12,(3,15),2,true,false⟩,⟨2,12,(3,16),1,false,false⟩,⟨0,7,(4,6),4,false,true⟩,⟨5,12,(4,8),1,true,true⟩,⟨2,12,(4,9),2,false,true⟩,⟨7,12,(4,10),3,true,true⟩,⟨0,12,(4,13),4,false,false⟩,⟨2,12,(4,15),2,false,false⟩,⟨5,12,(4,16),1,true,false⟩,⟨5,12,(5,7),0,false,true⟩,⟨7,12,(5,9),2,true,true⟩,⟨2,12,(5,10),3,false,true⟩,⟨2,12,(5,14),3,false,false⟩,⟨2,7,(5,16),3,true,true⟩,⟨7,12,(6,8),1,true,true⟩,⟨5,7,(6,11),1,false,false⟩,⟨2,7,(6,15),4,true,true⟩,⟨5,12,(7,9),2,false,true⟩,⟨2,12,(7,12),5,false,false⟩,⟨5,12,(7,15),2,false,false⟩,⟨2,5,(7,16),3,true,false⟩,⟨5,12,(8,10),3,false,true⟩,⟨0,7,(8,13),4,true,false⟩,⟨5,12,(8,14),3,false,false⟩,⟨7,12,(8,16),1,false,false⟩,⟨5,12,(9,11),4,false,true⟩,⟨5,12,(9,13),4,false,false⟩,⟨0,7,(9,14),3,true,false⟩,⟨7,12,(9,15),2,false,false⟩,⟨5,12,(10,12),5,false,false⟩,⟨7,12,(10,14),3,false,false⟩,⟨0,7,(10,15),2,true,false⟩,⟨2,12,(10,16),3,true,true⟩,⟨7,12,(11,13),4,false,false⟩,⟨2,12,(11,15),4,true,true⟩,⟨0,7,(11,16),1,true,false⟩,⟨2,12,(12,14),5,true,false⟩,⟨2,12,(13,15),4,true,false⟩,⟨2,12,(14,16),3,true,false⟩],[
  ([(1,10),(3,12),(0,6),(6,9),(3,6),(7,11)],[.inr ((1,10),(3,12),C8AdaptiveRow.word 0 1 10 11 12 3 2),.inr ((1,10),(0,6),C8AdaptiveRow.word 5 6 0 1 10 11 12),.inl ((1,10),(6,9),C8RimCover.word 1 2 3 4 5 6 9 10),.inl ((1,10),(3,6),C8RimCover.word 1 2 3 6 7 8 9 10),.inr ((1,10),(7,11),C8AdaptiveRow.word 0 1 10 11 7 6 5),.inr ((3,12),(0,6),C8AdaptiveRow.word 5 6 0 1 2 3 12),.inl ((3,12),(6,9),C8RimCover.word 3 4 5 6 9 10 11 12),.inl ((3,12),(3,6),C8RimCover.word 6 7 8 9 10 11 12 3),.inr ((3,12),(7,11),C8AdaptiveRow.word 0 1 2 3 12 11 7),.inr ((0,6),(6,9),C8AdaptiveRow.word 2 1 0 6 9 8 7),.inr ((0,6),(3,6),C8AdaptiveRow.word 2 1 0 6 3 4 5),.inr ((0,6),(7,11),C8AdaptiveRow.word 2 1 0 6 7 11 12),.inr ((6,9),(3,6),C8AdaptiveRow.word 2 3 6 9 10 11 12),.inr ((6,9),(7,11),C8AdaptiveRow.word 5 6 9 8 7 11 12),.inr ((3,6),(7,11),C8AdaptiveRow.word 5 4 3 6 7 11 12)]),
  ([(4,12),(6,14),(1,4),(1,15),(1,7),(0,13)],[.inr ((4,12),(6,14),C8AdaptiveRow.word 5 4 12 13 14 6 7),.inl ((4,12),(1,4),C8RimCover.word 12 13 14 15 16 0 1 4),.inl ((4,12),(1,15),C8RimCover.word 1 2 3 4 12 13 14 15),.inr ((4,12),(1,7),C8AdaptiveRow.word 0 1 7 6 5 4 12),.inr ((4,12),(0,13),C8AdaptiveRow.word 0 13 12 4 5 6 7),.inl ((6,14),(1,4),C8RimCover.word 4 5 6 14 15 16 0 1),.inl ((6,14),(1,15),C8RimCover.word 1 2 3 4 5 6 14 15),.inr ((6,14),(1,7),C8AdaptiveRow.word 0 1 7 6 14 13 12),.inr ((6,14),(0,13),C8AdaptiveRow.word 2 1 0 13 14 6 5),.inr ((1,4),(1,15),C8AdaptiveRow.word 0 16 15 1 4 3 2),.inr ((1,4),(1,7),C8AdaptiveRow.word 2 3 4 1 7 6 5),.inr ((1,4),(0,13),C8AdaptiveRow.word 2 3 4 1 0 13 12),.inr ((1,15),(1,7),C8AdaptiveRow.word 0 16 15 1 7 6 5),.inr ((1,15),(0,13),C8AdaptiveRow.word 2 1 15 16 0 13 12),.inr ((1,7),(0,13),C8AdaptiveRow.word 5 6 7 1 0 13 12)]),
  ([(5,13),(1,14),(2,5),(13,16),(2,16)],[.inr ((5,13),(1,14),C8AdaptiveRow.word 0 1 14 13 5 6 7),.inl ((5,13),(2,5),C8RimCover.word 13 14 15 16 0 1 2 5),.inl ((5,13),(13,16),C8RimCover.word 16 0 1 2 3 4 5 13),.inl ((5,13),(2,16),C8RimCover.word 2 3 4 5 13 14 15 16),.inr ((1,14),(2,5),C8AdaptiveRow.word 0 16 15 14 1 2 5),.inr ((1,14),(13,16),C8AdaptiveRow.word 0 1 14 15 16 13 12),.inr ((1,14),(2,16),C8AdaptiveRow.word 0 16 2 1 14 13 12),.inr ((2,5),(13,16),C8AdaptiveRow.word 5 2 1 0 16 13 12),.inr ((2,5),(2,16),C8AdaptiveRow.word 5 2 16 15 14 13 12),.inr ((13,16),(2,16),C8AdaptiveRow.word 5 4 3 2 16 13 12)]),
  ([(6,10),(8,12),(1,5),(12,16)],[.inr ((6,10),(8,12),C8AdaptiveRow.word 5 6 10 11 12 8 7),.inr ((6,10),(1,5),C8AdaptiveRow.word 0 1 5 6 10 11 12),.inr ((6,10),(12,16),C8AdaptiveRow.word 0 16 12 11 10 6 5),.inr ((8,12),(1,5),C8AdaptiveRow.word 0 1 5 6 7 8 12),.inr ((8,12),(12,16),C8AdaptiveRow.word 0 16 12 8 7 6 5),.inr ((1,5),(12,16),C8AdaptiveRow.word 7 6 5 1 0 16 12)]),
  ([(5,11),(2,11),(11,14),(7,10)],[.inr ((5,11),(2,11),C8AdaptiveRow.word 0 1 2 11 5 6 7),.inr ((5,11),(11,14),C8AdaptiveRow.word 7 6 5 11 14 13 12),.inr ((5,11),(7,10),C8AdaptiveRow.word 2 3 4 5 11 10 7),.inr ((2,11),(11,14),C8AdaptiveRow.word 0 1 2 11 14 13 12),.inl ((2,11),(7,10),C8RimCover.word 2 3 4 5 6 7 10 11),.inr ((11,14),(7,10),C8AdaptiveRow.word 0 16 15 14 11 10 7)]),
  ([(7,13),(10,13),(0,11)],[.inr ((7,13),(10,13),C8AdaptiveRow.word 5 6 7 13 10 11 12),.inr ((7,13),(0,11),C8AdaptiveRow.word 0 11 12 13 7 6 5),.inr ((10,13),(0,11),C8AdaptiveRow.word 2 1 0 11 10 13 12)]),
  ([(12,15),(8,11)],[.inr ((12,15),(8,11),C8AdaptiveRow.word 0 16 15 12 11 8 7)]),
  ([(0,14),(0,3)],[.inr ((0,14),(0,3),C8AdaptiveRow.word 5 4 3 0 14 13 12)]),
  ([(9,12),(4,7)],[.inr ((9,12),(4,7),C8AdaptiveRow.word 2 3 4 7 8 9 12)]),
  ([(2,13),(6,12)],[.inr ((2,13),(6,12),C8AdaptiveRow.word 0 1 2 13 12 6 5)]),
  ([(5,8),(2,6)],[.inr ((5,8),(2,6),C8AdaptiveRow.word 0 1 2 6 5 8 7)]),
  ([(1,12)],[]),
]⟩
private theorem check8 : C8AdaptiveRimCover.Checked p8 cover8 43 := by
  constructor <;> decide +kernel

private def p9 : List (Fin 17) := [0,2,5,7,14]
private def cover9 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨0,7,(0,2),0,false,true⟩,⟨5,14,(0,3),2,true,false⟩,⟨2,14,(0,4),2,false,false⟩,⟨7,14,(0,5),2,true,false⟩,⟨2,5,(0,8),2,true,false⟩,⟨7,14,(0,9),2,false,false⟩,⟨2,14,(0,11),2,true,true⟩,⟨0,7,(0,12),0,false,false⟩,⟨5,14,(0,14),5,true,false⟩,⟨2,14,(1,3),1,false,false⟩,⟨5,14,(1,4),1,true,false⟩,⟨7,14,(1,6),1,true,false⟩,⟨2,5,(1,9),1,true,false⟩,⟨2,14,(1,10),1,true,true⟩,⟨5,14,(1,13),4,true,true⟩,⟨5,14,(1,15),4,true,false⟩,⟨0,5,(1,16),1,true,true⟩,⟨0,7,(2,4),2,false,true⟩,⟨5,14,(2,5),0,false,false⟩,⟨7,14,(2,7),0,false,false⟩,⟨0,5,(2,8),2,false,false⟩,⟨2,5,(2,10),0,false,false⟩,⟨0,14,(2,11),2,false,true⟩,⟨7,14,(2,14),5,true,false⟩,⟨0,5,(2,15),2,true,true⟩,⟨5,14,(2,16),3,true,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨0,5,(3,7),3,false,false⟩,⟨2,5,(3,9),1,false,false⟩,⟨5,14,(3,11),2,true,true⟩,⟨0,14,(3,12),3,false,true⟩,⟨0,5,(3,14),3,true,true⟩,⟨7,14,(3,15),4,true,false⟩,⟨2,5,(3,16),3,true,true⟩,⟨0,7,(4,6),4,false,true⟩,⟨2,5,(4,8),2,false,false⟩,⟨5,14,(4,10),1,true,true⟩,⟨7,14,(4,12),3,true,true⟩,⟨0,14,(4,13),4,false,true⟩,⟨2,5,(4,15),4,true,true⟩,⟨7,14,(4,16),3,true,false⟩,⟨0,7,(5,7),5,false,false⟩,⟨5,14,(5,9),0,false,true⟩,⟨7,14,(5,11),2,true,true⟩,⟨2,5,(5,14),5,true,false⟩,⟨2,14,(5,16),3,false,false⟩,⟨2,7,(6,8),4,false,false⟩,⟨7,14,(6,10),1,true,true⟩,⟨5,7,(6,11),1,false,false⟩,⟨2,14,(6,15),4,false,false⟩,⟨7,14,(7,9),0,false,true⟩,⟨5,14,(7,11),2,false,true⟩,⟨0,7,(7,12),5,true,false⟩,⟨2,5,(7,16),3,true,false⟩,⟨7,14,(8,10),1,false,true⟩,⟨5,14,(8,12),3,false,true⟩,⟨0,7,(8,13),4,true,false⟩,⟨5,14,(8,16),3,false,false⟩,⟨7,14,(9,11),2,false,true⟩,⟨5,14,(9,13),4,false,true⟩,⟨0,7,(9,14),3,true,false⟩,⟨5,14,(9,15),4,false,false⟩,⟨7,14,(10,12),3,false,true⟩,⟨5,14,(10,14),5,false,false⟩,⟨0,7,(10,15),2,true,false⟩,⟨7,14,(10,16),3,false,false⟩,⟨7,14,(11,13),4,false,true⟩,⟨7,14,(11,15),4,false,false⟩,⟨0,7,(11,16),1,true,false⟩,⟨7,14,(12,14),5,false,false⟩,⟨2,14,(12,16),3,true,true⟩,⟨2,14,(13,15),4,true,true⟩],[
  ([(14,16)],[]),
  ([(1,14)],[]),
  ([(1,5)],[]),
  ([(10,13)],[]),
  ([(2,6)],[]),
  ([(1,7)],[]),
  ([(5,8)],[]),
  ([(7,13)],[]),
  ([(6,9)],[]),
  ([(12,15)],[]),
  ([(0,6)],[]),
  ([(11,14)],[]),
  ([(0,15)],[]),
  ([(0,13)],[]),
  ([(6,12)],[]),
  ([(6,14),(3,6)],[.inl ((6,14),(3,6),C8RimCover.word 14 15 16 0 1 2 3 6)]),
  ([(5,13),(13,16)],[.inl ((5,13),(13,16),C8RimCover.word 16 0 1 2 3 4 5 13)]),
  ([(7,10),(3,8)],[.inl ((7,10),(3,8),C8RimCover.word 3 4 5 6 7 10 9 8)]),
  ([(8,14)],[]),
  ([(8,11),(4,9)],[.inl ((8,11),(4,9),C8RimCover.word 4 5 6 7 8 11 10 9)]),
  ([(4,7),(7,15)],[.inl ((4,7),(7,15),C8RimCover.word 15 16 0 1 2 3 4 7)]),
  ([(2,13),(5,10)],[.inl ((2,13),(5,10),C8RimCover.word 2 3 4 5 10 11 12 13)]),
  ([(1,12)],[]),
  ([(9,12)],[]),
]⟩
private theorem check9 : C8AdaptiveRimCover.Checked p9 cover9 43 := by
  constructor <;> decide +kernel

private def p10 : List (Fin 17) := [0,2,5,7,15]
private def cover10 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨5,15,(0,2),3,true,false⟩,⟨7,15,(0,4),3,true,false⟩,⟨2,15,(0,5),3,false,false⟩,⟨5,15,(0,8),3,false,false⟩,⟨2,15,(0,12),2,true,true⟩,⟨5,15,(0,15),5,true,false⟩,⟨5,15,(1,3),2,true,false⟩,⟨2,15,(1,4),2,false,false⟩,⟨7,15,(1,5),2,true,false⟩,⟨5,7,(1,6),4,true,true⟩,⟨5,15,(1,7),2,false,false⟩,⟨7,15,(1,9),2,false,false⟩,⟨0,2,(1,13),4,true,true⟩,⟨5,15,(1,14),4,true,true⟩,⟨5,15,(1,16),4,true,false⟩,⟨5,15,(2,4),1,true,false⟩,⟨7,15,(2,6),1,true,false⟩,⟨7,15,(2,8),1,false,false⟩,⟨2,15,(2,10),0,false,true⟩,⟨5,15,(2,13),3,true,true⟩,⟨7,15,(2,15),5,true,false⟩,⟨5,15,(3,5),0,false,false⟩,⟨7,15,(3,7),0,false,false⟩,⟨2,5,(3,9),1,false,false⟩,⟨2,15,(3,11),1,false,true⟩,⟨5,15,(3,12),2,true,true⟩,⟨7,15,(3,14),4,true,true⟩,⟨7,15,(3,16),4,true,false⟩,⟨0,7,(4,6),4,false,true⟩,⟨2,5,(4,8),2,false,false⟩,⟨2,7,(4,10),2,false,false⟩,⟨2,15,(4,12),2,false,true⟩,⟨7,15,(4,13),3,true,true⟩,⟨2,5,(4,15),4,true,true⟩,⟨0,15,(4,16),4,false,false⟩,⟨0,7,(5,7),5,false,false⟩,⟨2,7,(5,9),3,false,false⟩,⟨5,15,(5,10),0,false,true⟩,⟨2,15,(5,13),3,false,true⟩,⟨2,5,(5,14),5,true,false⟩,⟨2,7,(5,16),3,true,true⟩,⟨2,7,(6,8),4,false,false⟩,⟨7,15,(6,11),1,true,true⟩,⟨2,15,(6,14),4,false,true⟩,⟨2,7,(6,15),4,true,true⟩,⟨7,15,(7,10),0,false,true⟩,⟨5,15,(7,12),2,false,true⟩,⟨2,15,(7,15),5,false,false⟩,⟨2,5,(7,16),3,true,false⟩,⟨7,15,(8,11),1,false,true⟩,⟨5,15,(8,13),3,false,true⟩,⟨7,15,(9,12),2,false,true⟩,⟨5,15,(9,14),4,false,true⟩,⟨7,15,(10,13),3,false,true⟩,⟨5,15,(10,15),5,false,false⟩,⟨7,15,(11,14),4,false,true⟩,⟨7,15,(11,16),4,false,false⟩,⟨7,15,(12,15),5,false,false⟩,⟨2,15,(13,16),3,true,true⟩],[
  ([(8,16),(2,11),(3,6)],[.inl ((8,16),(2,11),C8RimCover.word 8 9 10 11 2 1 0 16),.inl ((8,16),(3,6),C8RimCover.word 6 7 8 16 0 1 2 3),.inl ((2,11),(3,6),C8RimCover.word 2 3 6 7 8 9 10 11)]),
  ([(0,9),(12,14),(7,13)],[.inl ((0,9),(12,14),C8RimCover.word 9 10 11 12 14 15 16 0),.inl ((0,9),(7,13),C8RimCover.word 7 8 9 0 16 15 14 13),.inl ((12,14),(7,13),C8RimCover.word 7 8 9 10 11 12 14 13)]),
  ([(8,14),(5,11),(2,14)],[.inl ((8,14),(5,11),C8RimCover.word 5 6 7 8 14 13 12 11),.inl ((8,14),(2,14),C8RimCover.word 2 3 4 5 6 7 8 14),.inl ((5,11),(2,14),C8RimCover.word 2 3 4 5 11 12 13 14)]),
  ([(9,15),(1,12),(4,9)],[.inl ((9,15),(1,12),C8RimCover.word 9 10 11 12 1 0 16 15),.inl ((9,15),(4,9),C8RimCover.word 15 16 0 1 2 3 4 9),.inl ((1,12),(4,9),C8RimCover.word 1 2 3 4 9 10 11 12)]),
  ([(1,10),(4,7)],[.inl ((1,10),(4,7),C8RimCover.word 1 2 3 4 7 8 9 10)]),
  ([(0,11),(3,8)],[.inl ((0,11),(3,8),C8RimCover.word 0 1 2 3 8 9 10 11)]),
  ([(2,7),(6,9)],[.inl ((2,7),(6,9),C8RimCover.word 2 3 4 5 6 9 8 7)]),
  ([(6,12),(11,13)],[.inl ((6,12),(11,13),C8RimCover.word 6 7 8 9 10 11 13 12)]),
  ([(10,14),(7,11)],[.inl ((10,14),(7,11),C8RimCover.word 7 8 9 10 14 13 12 11)]),
  ([(10,16),(9,11)],[.inl ((10,16),(9,11),C8RimCover.word 9 10 16 15 14 13 12 11)]),
  ([(9,13),(6,10)],[.inl ((9,13),(6,10),C8RimCover.word 6 7 8 9 13 12 11 10)]),
  ([(2,5),(3,15)],[.inl ((2,5),(3,15),C8RimCover.word 3 4 5 2 1 0 16 15)]),
  ([(8,12),(11,15)],[.inl ((8,12),(11,15),C8RimCover.word 8 9 10 11 15 14 13 12)]),
  ([(2,16)],[]),
  ([(12,16)],[]),
  ([(13,15)],[]),
  ([(0,6)],[]),
  ([(10,12)],[]),
  ([(7,9)],[]),
  ([(0,3)],[]),
  ([(1,15)],[]),
  ([(5,8)],[]),
  ([(8,10)],[]),
  ([(0,14)],[]),
  ([(14,16)],[]),
  ([(0,13)],[]),
]⟩
private theorem check10 : C8AdaptiveRimCover.Checked p10 cover10 43 := by
  constructor <;> decide +kernel

private def p13 : List (Fin 17) := [0,2,5,10,12]
private def cover13 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨2,12,(0,2),0,false,false⟩,⟨5,12,(0,5),0,false,false⟩,⟨2,5,(0,8),2,true,false⟩,⟨2,12,(0,9),2,true,true⟩,⟨5,12,(0,12),5,true,false⟩,⟨2,10,(0,13),2,true,false⟩,⟨2,12,(0,15),2,true,false⟩,⟨2,10,(1,6),1,true,true⟩,⟨5,10,(1,9),4,true,true⟩,⟨5,12,(1,13),4,true,false⟩,⟨2,10,(1,14),1,true,false⟩,⟨2,12,(1,16),1,true,false⟩,⟨2,10,(2,5),0,false,true⟩,⟨2,12,(2,7),0,false,true⟩,⟨5,10,(2,8),3,true,true⟩,⟨5,12,(2,10),3,true,true⟩,⟨0,10,(2,13),2,false,false⟩,⟨5,12,(2,14),3,true,false⟩,⟨2,10,(2,15),0,false,false⟩,⟨2,10,(3,6),1,false,true⟩,⟨5,10,(3,7),2,true,true⟩,⟨2,12,(3,8),1,false,true⟩,⟨5,12,(3,9),2,true,true⟩,⟨0,10,(3,12),3,false,false⟩,⟨2,10,(3,14),1,false,false⟩,⟨5,12,(3,15),2,true,false⟩,⟨2,12,(3,16),1,false,false⟩,⟨5,10,(4,6),1,true,true⟩,⟨2,10,(4,7),2,false,true⟩,⟨5,12,(4,8),1,true,true⟩,⟨2,12,(4,9),2,false,true⟩,⟨2,10,(4,13),2,false,false⟩,⟨2,12,(4,15),2,false,false⟩,⟨5,12,(4,16),1,true,false⟩,⟨5,12,(5,7),0,false,true⟩,⟨2,10,(5,8),3,false,true⟩,⟨2,12,(5,10),3,false,true⟩,⟨2,12,(5,14),3,false,false⟩,⟨5,12,(6,8),1,false,true⟩,⟨2,10,(6,9),4,false,true⟩,⟨10,12,(6,11),4,true,true⟩,⟨5,10,(6,14),1,false,false⟩,⟨2,5,(6,15),4,true,false⟩,⟨5,12,(7,9),2,false,true⟩,⟨2,10,(7,10),5,false,false⟩,⟨2,12,(7,12),5,false,false⟩,⟨5,10,(7,13),2,false,false⟩,⟨5,12,(7,15),2,false,false⟩,⟨2,5,(7,16),3,true,false⟩,⟨5,12,(8,10),3,false,true⟩,⟨5,10,(8,12),3,false,false⟩,⟨5,12,(8,14),3,false,false⟩,⟨2,10,(8,16),3,true,true⟩,⟨5,12,(9,11),4,false,true⟩,⟨5,12,(9,13),4,false,false⟩,⟨2,10,(9,15),4,true,true⟩,⟨5,12,(10,12),5,false,false⟩,⟨2,10,(10,14),5,true,false⟩,⟨2,12,(10,16),3,true,true⟩,⟨0,12,(11,13),4,true,true⟩,⟨2,12,(11,15),4,true,true⟩,⟨10,12,(11,16),1,false,false⟩,⟨2,12,(12,14),5,true,false⟩,⟨2,10,(12,16),3,true,false⟩,⟨2,12,(13,15),4,true,false⟩,⟨2,12,(14,16),3,true,false⟩],[
  ([(1,5)],[]),
  ([(1,12)],[]),
  ([(0,4)],[]),
  ([(10,13)],[]),
  ([(5,11)],[]),
  ([(0,11)],[]),
  ([(1,3)],[]),
  ([(9,12)],[]),
  ([(6,10)],[]),
  ([(2,4)],[]),
  ([(7,11)],[]),
  ([(6,12)],[]),
  ([(1,10),(1,4)],[.inl ((1,10),(1,4),C8RimCover.word 4 5 6 7 8 9 10 1)]),
  ([(2,11),(8,11)],[.inl ((2,11),(8,11),C8RimCover.word 2 3 4 5 6 7 8 11)]),
  ([(11,14),(3,11)],[.inl ((11,14),(3,11),C8RimCover.word 14 15 16 0 1 2 3 11)]),
  ([(3,5),(4,10)],[.inl ((3,5),(4,10),C8RimCover.word 3 4 10 9 8 7 6 5)]),
  ([(2,6),(5,9)],[.inl ((2,6),(5,9),C8RimCover.word 2 3 4 5 9 8 7 6)]),
  ([(0,3),(5,13)],[.inl ((0,3),(5,13),C8RimCover.word 3 4 5 13 14 15 16 0)]),
  ([(1,15),(4,12)],[.inl ((1,15),(4,12),C8RimCover.word 1 2 3 4 12 13 14 15)]),
  ([(2,16)],[]),
  ([(12,15),(8,13)],[.inl ((12,15),(8,13),C8RimCover.word 8 9 10 11 12 15 14 13)]),
  ([(0,14),(10,15)],[.inl ((0,14),(10,15),C8RimCover.word 10 11 12 13 14 0 16 15)]),
  ([(1,7),(9,14)],[.inl ((1,7),(9,14),C8RimCover.word 7 8 9 14 15 16 0 1)]),
  ([(5,16)],[]),
  ([(13,16)],[]),
  ([(0,6)],[]),
]⟩
private theorem check13 : C8AdaptiveRimCover.Checked p13 cover13 43 := by
  constructor <;> decide +kernel

private def p15 : List (Fin 17) := [0,2,5,10,15]
private def cover15 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨5,15,(0,2),3,true,false⟩,⟨2,15,(0,5),3,false,false⟩,⟨5,15,(0,8),3,false,false⟩,⟨2,15,(0,12),2,true,true⟩,⟨10,15,(0,13),3,false,false⟩,⟨5,15,(0,15),5,true,false⟩,⟨5,15,(1,3),2,true,false⟩,⟨2,15,(1,4),2,false,false⟩,⟨2,10,(1,6),1,true,true⟩,⟨5,15,(1,7),2,false,false⟩,⟨5,10,(1,9),4,true,true⟩,⟨10,15,(1,12),2,false,false⟩,⟨0,2,(1,13),4,true,true⟩,⟨5,15,(1,14),4,true,true⟩,⟨5,15,(1,16),4,true,false⟩,⟨5,15,(2,4),1,true,false⟩,⟨2,10,(2,5),0,false,true⟩,⟨5,15,(2,6),1,false,false⟩,⟨0,10,(2,7),2,false,true⟩,⟨5,10,(2,8),3,true,true⟩,⟨2,15,(2,10),0,false,true⟩,⟨10,15,(2,11),1,false,false⟩,⟨5,15,(2,13),3,true,true⟩,⟨2,10,(2,15),0,false,false⟩,⟨5,15,(3,5),0,false,false⟩,⟨2,10,(3,6),1,false,true⟩,⟨5,10,(3,7),2,true,true⟩,⟨0,10,(3,8),3,false,true⟩,⟨2,5,(3,9),1,false,false⟩,⟨2,15,(3,11),1,false,true⟩,⟨5,15,(3,12),2,true,true⟩,⟨2,10,(3,14),1,false,false⟩,⟨2,5,(3,16),3,true,true⟩,⟨5,10,(4,6),1,true,true⟩,⟨2,10,(4,7),2,false,true⟩,⟨2,5,(4,8),2,false,false⟩,⟨0,10,(4,9),4,false,true⟩,⟨2,15,(4,12),2,false,true⟩,⟨2,10,(4,13),2,false,false⟩,⟨2,5,(4,15),4,true,true⟩,⟨0,15,(4,16),4,false,false⟩,⟨2,10,(5,8),3,false,true⟩,⟨5,15,(5,10),0,false,true⟩,⟨2,15,(5,13),3,false,true⟩,⟨2,5,(5,14),5,true,false⟩,⟨2,10,(6,9),4,false,true⟩,⟨5,15,(6,11),1,false,true⟩,⟨10,15,(6,14),4,true,true⟩,⟨2,5,(6,15),4,true,false⟩,⟨2,10,(7,10),5,false,false⟩,⟨5,15,(7,12),2,false,true⟩,⟨10,15,(7,13),3,true,true⟩,⟨2,15,(7,15),5,false,false⟩,⟨2,5,(7,16),3,true,false⟩,⟨10,15,(8,12),2,true,true⟩,⟨5,15,(8,13),3,false,true⟩,⟨0,10,(8,14),3,true,true⟩,⟨2,10,(8,16),3,true,true⟩,⟨10,15,(9,11),1,true,true⟩,⟨0,10,(9,13),4,true,true⟩,⟨5,15,(9,14),4,false,true⟩,⟨2,10,(9,15),4,true,true⟩,⟨0,10,(10,12),5,true,false⟩,⟨2,10,(10,14),5,true,false⟩,⟨5,15,(10,15),5,false,false⟩,⟨0,10,(11,13),4,true,false⟩,⟨2,10,(11,15),4,true,false⟩,⟨0,15,(11,16),1,true,true⟩,⟨0,10,(12,14),3,true,false⟩,⟨2,10,(12,16),3,true,false⟩,⟨0,10,(13,15),2,true,false⟩,⟨2,15,(13,16),3,true,true⟩,⟨10,15,(14,16),4,false,false⟩],[
  ([(2,14),(6,12)],[.inl ((2,14),(6,12),C8RimCover.word 2 3 4 5 6 12 13 14)]),
  ([(3,15),(4,10)],[.inl ((3,15),(4,10),C8RimCover.word 3 4 10 11 12 13 14 15)]),
  ([(0,9),(0,3)],[.inl ((0,9),(0,3),C8RimCover.word 3 4 5 6 7 8 9 0)]),
  ([(0,6),(5,7)],[.inl ((0,6),(5,7),C8RimCover.word 0 1 2 3 4 5 7 6)]),
  ([(7,11)],[]),
  ([(1,15)],[]),
  ([(6,8)],[]),
  ([(5,9)],[]),
  ([(11,14)],[]),
  ([(5,16)],[]),
  ([(8,10)],[]),
  ([(12,15)],[]),
  ([(8,11)],[]),
  ([(10,16)],[]),
  ([(2,16)],[]),
  ([(0,4)],[]),
  ([(10,13)],[]),
  ([(0,14)],[]),
  ([(1,5)],[]),
  ([(5,11)],[]),
  ([(7,9)],[]),
  ([(6,10)],[]),
  ([(0,11)],[]),
  ([(9,12)],[]),
  ([(1,10)],[]),
]⟩
private theorem check15 : C8AdaptiveRimCover.Checked p15 cover15 43 := by
  constructor <;> decide +kernel

private def p16 : List (Fin 17) := [0,2,5,12,14]
private def cover16 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨2,12,(0,2),0,false,false⟩,⟨5,14,(0,3),2,true,false⟩,⟨2,14,(0,4),2,false,false⟩,⟨5,12,(0,5),0,false,false⟩,⟨2,5,(0,8),2,true,false⟩,⟨2,12,(0,9),2,true,true⟩,⟨2,14,(0,11),2,true,true⟩,⟨5,12,(0,12),5,true,false⟩,⟨5,14,(0,14),5,true,false⟩,⟨2,12,(0,15),2,true,false⟩,⟨2,14,(1,3),1,false,false⟩,⟨5,14,(1,4),1,true,false⟩,⟨5,14,(1,6),1,false,false⟩,⟨2,5,(1,9),1,true,false⟩,⟨2,14,(1,10),1,true,true⟩,⟨12,14,(1,13),1,false,false⟩,⟨5,14,(1,15),4,true,false⟩,⟨2,12,(1,16),1,true,false⟩,⟨5,14,(2,5),0,false,false⟩,⟨2,12,(2,7),0,false,true⟩,⟨0,5,(2,8),2,false,false⟩,⟨5,12,(2,10),3,true,true⟩,⟨0,14,(2,11),2,false,true⟩,⟨5,12,(2,14),3,true,false⟩,⟨0,12,(2,15),2,false,false⟩,⟨5,14,(2,16),3,true,false⟩,⟨0,5,(3,7),3,false,false⟩,⟨2,12,(3,8),1,false,true⟩,⟨5,12,(3,9),2,true,true⟩,⟨5,14,(3,11),2,true,true⟩,⟨0,14,(3,12),3,false,true⟩,⟨0,12,(3,14),3,false,false⟩,⟨5,12,(3,15),2,true,false⟩,⟨2,12,(3,16),1,false,false⟩,⟨0,5,(4,6),4,false,false⟩,⟨5,12,(4,8),1,true,true⟩,⟨2,12,(4,9),2,false,true⟩,⟨5,14,(4,10),1,true,true⟩,⟨0,14,(4,13),4,false,true⟩,⟨2,12,(4,15),2,false,false⟩,⟨5,12,(4,16),1,true,false⟩,⟨5,12,(5,7),0,false,true⟩,⟨5,14,(5,9),0,false,true⟩,⟨2,12,(5,10),3,false,true⟩,⟨2,12,(5,14),3,false,false⟩,⟨2,14,(5,16),3,false,false⟩,⟨5,12,(6,8),1,false,true⟩,⟨5,14,(6,10),1,false,true⟩,⟨2,12,(6,11),4,false,true⟩,⟨2,14,(6,15),4,false,false⟩,⟨5,12,(7,9),2,false,true⟩,⟨5,14,(7,11),2,false,true⟩,⟨2,12,(7,12),5,false,false⟩,⟨5,12,(7,15),2,false,false⟩,⟨2,5,(7,16),3,true,false⟩,⟨5,12,(8,10),3,false,true⟩,⟨5,14,(8,12),3,false,true⟩,⟨12,14,(8,13),4,true,true⟩,⟨5,12,(8,14),3,false,false⟩,⟨5,14,(8,16),3,false,false⟩,⟨5,12,(9,11),4,false,true⟩,⟨5,14,(9,13),4,false,true⟩,⟨5,14,(9,15),4,false,false⟩,⟨5,12,(10,12),5,false,false⟩,⟨5,14,(10,14),5,false,false⟩,⟨2,12,(10,16),3,true,true⟩,⟨0,12,(11,13),4,true,true⟩,⟨2,12,(11,15),4,true,true⟩,⟨2,12,(12,14),5,true,false⟩,⟨2,14,(12,16),3,true,true⟩,⟨2,14,(13,15),4,true,true⟩,⟨2,12,(14,16),3,true,false⟩],[
  ([(10,13)],[]),
  ([(11,14)],[]),
  ([(1,14)],[]),
  ([(6,9)],[]),
  ([(1,12)],[]),
  ([(2,4)],[]),
  ([(2,6)],[]),
  ([(1,5)],[]),
  ([(4,7)],[]),
  ([(3,5)],[]),
  ([(5,8)],[]),
  ([(6,12)],[]),
  ([(0,13)],[]),
  ([(2,13)],[]),
  ([(7,13)],[]),
  ([(7,10),(9,14)],[.inl ((7,10),(9,14),C8RimCover.word 7 8 9 14 13 12 11 10)]),
  ([(9,12),(11,16)],[.inl ((9,12),(11,16),C8RimCover.word 9 10 11 16 15 14 13 12)]),
  ([(5,11)],[]),
  ([(0,6),(10,15)],[.inl ((0,6),(10,15),C8RimCover.word 6 7 8 9 10 15 16 0)]),
  ([(1,7)],[]),
  ([(8,11)],[]),
  ([(5,13),(13,16)],[.inl ((5,13),(13,16),C8RimCover.word 16 0 1 2 3 4 5 13)]),
  ([(6,14),(3,6)],[.inl ((6,14),(3,6),C8RimCover.word 14 15 16 0 1 2 3 6)]),
  ([(4,12),(12,15)],[.inl ((4,12),(12,15),C8RimCover.word 15 16 0 1 2 3 4 12)]),
]⟩
private theorem check16 : C8AdaptiveRimCover.Checked p16 cover16 43 := by
  constructor <;> decide +kernel

private def p17 : List (Fin 17) := [0,2,5,12,15]
private def cover17 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨5,15,(0,2),3,true,false⟩,⟨5,12,(0,5),0,false,false⟩,⟨5,15,(0,8),3,false,false⟩,⟨12,15,(0,9),3,true,false⟩,⟨5,12,(0,12),5,true,false⟩,⟨5,15,(0,15),5,true,false⟩,⟨5,15,(1,3),2,true,false⟩,⟨2,15,(1,4),2,false,false⟩,⟨0,2,(1,6),1,false,false⟩,⟨5,15,(1,7),2,false,false⟩,⟨2,5,(1,9),1,true,false⟩,⟨12,15,(1,10),2,true,false⟩,⟨5,12,(1,13),4,true,false⟩,⟨12,15,(1,14),2,false,false⟩,⟨5,15,(1,16),4,true,false⟩,⟨5,15,(2,4),1,true,false⟩,⟨5,15,(2,6),1,false,false⟩,⟨2,12,(2,7),0,false,true⟩,⟨0,5,(2,8),2,false,false⟩,⟨5,12,(2,10),3,true,true⟩,⟨12,15,(2,11),1,true,false⟩,⟨12,15,(2,13),1,false,false⟩,⟨5,12,(2,14),3,true,false⟩,⟨0,12,(2,15),2,false,false⟩,⟨5,15,(3,5),0,false,false⟩,⟨0,5,(3,7),3,false,false⟩,⟨2,12,(3,8),1,false,true⟩,⟨5,12,(3,9),2,true,true⟩,⟨2,15,(3,11),1,false,true⟩,⟨12,15,(3,12),0,false,false⟩,⟨0,12,(3,14),3,false,false⟩,⟨5,12,(3,15),2,true,false⟩,⟨2,12,(3,16),1,false,false⟩,⟨0,5,(4,6),4,false,false⟩,⟨5,12,(4,8),1,true,true⟩,⟨2,12,(4,9),2,false,true⟩,⟨2,15,(4,12),2,false,true⟩,⟨0,12,(4,13),4,false,false⟩,⟨2,12,(4,15),2,false,false⟩,⟨5,12,(4,16),1,true,false⟩,⟨5,12,(5,7),0,false,true⟩,⟨5,15,(5,10),0,false,true⟩,⟨2,15,(5,13),3,false,true⟩,⟨2,12,(5,14),3,false,false⟩,⟨5,12,(6,8),1,false,true⟩,⟨5,15,(6,11),1,false,true⟩,⟨2,15,(6,14),4,false,true⟩,⟨2,5,(6,15),4,true,false⟩,⟨5,12,(7,9),2,false,true⟩,⟨5,15,(7,12),2,false,true⟩,⟨12,15,(7,15),5,true,false⟩,⟨2,5,(7,16),3,true,false⟩,⟨5,12,(8,10),3,false,true⟩,⟨5,15,(8,13),3,false,true⟩,⟨12,15,(8,14),4,true,true⟩,⟨12,15,(8,16),4,true,false⟩,⟨5,12,(9,11),4,false,true⟩,⟨12,15,(9,13),3,true,true⟩,⟨5,15,(9,14),4,false,true⟩,⟨0,12,(9,15),2,true,true⟩,⟨5,12,(10,12),5,false,false⟩,⟨0,12,(10,14),3,true,true⟩,⟨5,15,(10,15),5,false,false⟩,⟨2,12,(10,16),3,true,true⟩,⟨0,12,(11,13),4,true,true⟩,⟨2,12,(11,15),4,true,true⟩,⟨0,15,(11,16),1,true,true⟩,⟨2,12,(12,14),5,true,false⟩,⟨2,12,(13,15),4,true,false⟩,⟨2,15,(13,16),3,true,true⟩,⟨2,12,(14,16),3,true,false⟩],[
  ([(1,15),(12,15),(0,13),(2,5),(0,4)],[.inr ((1,15),(12,15),C8AdaptiveRow.word 5 4 3 2 1 15 12),.inr ((1,15),(0,13),C8AdaptiveRow.word 2 1 15 16 0 13 12),.inr ((1,15),(2,5),C8AdaptiveRow.word 5 2 1 15 14 13 12),.inr ((1,15),(0,4),C8AdaptiveRow.word 2 1 15 16 0 4 5),.inr ((12,15),(0,13),C8AdaptiveRow.word 2 1 0 13 14 15 12),.inr ((12,15),(2,5),C8AdaptiveRow.word 5 2 1 0 16 15 12),.inr ((12,15),(0,4),C8AdaptiveRow.word 2 3 4 0 16 15 12),.inr ((0,13),(2,5),C8AdaptiveRow.word 5 2 1 0 13 14 15),.inr ((0,13),(0,4),C8AdaptiveRow.word 2 3 4 0 13 14 15),.inr ((2,5),(0,4),C8AdaptiveRow.word 5 2 3 4 0 16 15)]),
  ([(2,16),(0,6)],[.inr ((2,16),(0,6),C8AdaptiveRow.word 5 6 0 1 2 16 15)]),
  ([(0,3),(1,5)],[.inr ((0,3),(1,5),C8AdaptiveRow.word 5 1 2 3 0 16 15)]),
  ([(0,14),(12,16)],[.inr ((0,14),(12,16),C8AdaptiveRow.word 2 1 0 14 15 16 12)]),
  ([(5,11),(5,16)],[.inr ((5,11),(5,16),C8AdaptiveRow.word 2 1 0 16 5 11 12)]),
  ([(6,12),(0,11),(1,12)],[.inr ((6,12),(0,11),C8AdaptiveRow.word 2 1 0 11 12 6 5),.inr ((6,12),(1,12),C8AdaptiveRow.word 5 6 12 1 0 16 15),.inr ((0,11),(1,12),C8AdaptiveRow.word 2 1 12 11 0 16 15)]),
  ([(7,11),(6,9),(9,12),(3,6)],[.inr ((7,11),(6,9),C8AdaptiveRow.word 5 6 9 8 7 11 12),.inr ((7,11),(9,12),C8AdaptiveRow.word 5 6 7 11 10 9 12),.inr ((7,11),(3,6),C8AdaptiveRow.word 5 4 3 6 7 11 12),.inr ((6,9),(9,12),C8AdaptiveRow.word 2 3 4 5 6 9 12),.inr ((6,9),(3,6),C8AdaptiveRow.word 2 3 6 9 10 11 12),.inr ((9,12),(3,6),C8AdaptiveRow.word 2 3 6 7 8 9 12)]),
  ([(6,10),(8,11),(11,14),(5,8)],[.inr ((6,10),(8,11),C8AdaptiveRow.word 5 6 10 9 8 11 12),.inr ((6,10),(11,14),C8AdaptiveRow.word 5 6 10 11 14 13 12),.inr ((6,10),(5,8),C8AdaptiveRow.word 5 8 7 6 10 11 12),.inr ((8,11),(11,14),C8AdaptiveRow.word 5 6 7 8 11 14 15),.inr ((8,11),(5,8),C8AdaptiveRow.word 2 3 4 5 8 11 12),.inr ((11,14),(5,8),C8AdaptiveRow.word 5 8 9 10 11 14 15)]),
  ([(10,13),(4,10),(7,10),(8,12)],[.inr ((10,13),(4,10),C8AdaptiveRow.word 2 3 4 10 13 14 15),.inr ((10,13),(7,10),C8AdaptiveRow.word 5 6 7 10 13 14 15),.inr ((10,13),(8,12),C8AdaptiveRow.word 12 8 9 10 13 14 15),.inr ((4,10),(7,10),C8AdaptiveRow.word 2 3 4 10 7 6 5),.inl ((4,10),(8,12),C8RimCover.word 4 5 6 7 8 12 11 10),.inr ((7,10),(8,12),C8AdaptiveRow.word 5 6 7 10 9 8 12)]),
  ([(7,13),(5,9),(4,7)],[.inl ((7,13),(5,9),C8RimCover.word 5 6 7 13 12 11 10 9),.inr ((7,13),(4,7),C8AdaptiveRow.word 2 3 4 7 13 14 15),.inr ((5,9),(4,7),C8AdaptiveRow.word 2 3 4 7 8 9 5)]),
]⟩
private theorem check17 : C8AdaptiveRimCover.Checked p17 cover17 43 := by
  constructor <;> decide +kernel

private def p18 : List (Fin 17) := [0,2,7,9,12]
private def cover18 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨2,12,(0,2),0,false,false⟩,⟨2,7,(0,4),2,true,true⟩,⟨2,9,(0,6),2,true,true⟩,⟨9,12,(0,9),0,false,false⟩,⟨2,9,(0,12),2,true,false⟩,⟨0,9,(0,14),0,false,false⟩,⟨2,12,(0,15),2,true,false⟩,⟨2,7,(1,3),1,true,true⟩,⟨2,9,(1,5),1,true,true⟩,⟨0,2,(1,6),1,false,false⟩,⟨2,9,(1,13),1,true,false⟩,⟨2,12,(1,16),1,true,false⟩,⟨2,9,(2,4),0,false,true⟩,⟨0,9,(2,6),2,false,true⟩,⟨2,12,(2,7),0,false,true⟩,⟨0,7,(2,10),2,false,false⟩,⟨2,9,(2,14),0,false,false⟩,⟨0,12,(2,15),2,false,false⟩,⟨2,9,(3,5),1,false,true⟩,⟨0,9,(3,7),3,false,true⟩,⟨7,9,(3,8),4,true,true⟩,⟨0,7,(3,9),3,false,false⟩,⟨7,12,(3,11),4,true,true⟩,⟨0,12,(3,14),3,false,false⟩,⟨2,12,(3,16),1,false,false⟩,⟨2,9,(4,6),2,false,true⟩,⟨0,9,(4,8),4,false,true⟩,⟨2,12,(4,9),2,false,true⟩,⟨7,12,(4,10),3,true,true⟩,⟨9,12,(4,12),5,true,false⟩,⟨0,12,(4,13),4,false,false⟩,⟨2,12,(4,15),2,false,false⟩,⟨2,9,(5,7),3,false,true⟩,⟨7,12,(5,9),2,true,true⟩,⟨2,12,(5,10),3,false,true⟩,⟨9,12,(5,11),4,true,true⟩,⟨9,12,(5,13),4,true,false⟩,⟨2,12,(5,14),3,false,false⟩,⟨2,7,(5,16),3,true,true⟩,⟨7,12,(6,8),1,true,true⟩,⟨9,12,(6,10),3,true,true⟩,⟨2,12,(6,11),4,false,true⟩,⟨9,12,(6,14),3,true,false⟩,⟨2,7,(6,15),4,true,true⟩,⟨2,9,(7,9),5,false,false⟩,⟨2,12,(7,12),5,false,false⟩,⟨9,12,(7,15),2,true,false⟩,⟨2,9,(7,16),3,true,true⟩,⟨7,9,(8,13),1,false,false⟩,⟨9,12,(8,16),1,true,false⟩,⟨0,9,(9,12),5,true,false⟩,⟨2,9,(9,14),5,true,false⟩,⟨7,12,(9,15),2,false,false⟩,⟨0,9,(10,13),4,true,false⟩,⟨7,12,(10,14),3,false,false⟩,⟨2,9,(10,15),4,true,false⟩,⟨9,12,(10,16),1,false,false⟩,⟨7,12,(11,13),4,false,false⟩,⟨0,9,(11,14),3,true,false⟩,⟨9,12,(11,15),2,false,false⟩,⟨2,9,(11,16),3,true,false⟩,⟨2,12,(12,14),5,true,false⟩,⟨0,9,(12,15),2,true,false⟩,⟨2,12,(13,15),4,true,false⟩,⟨0,9,(13,16),1,true,false⟩,⟨2,12,(14,16),3,true,false⟩],[
  ([(1,10),(0,5),(8,14)],[.inl ((1,10),(0,5),C8RimCover.word 0 1 10 9 8 7 6 5),.inl ((1,10),(8,14),C8RimCover.word 8 9 10 1 0 16 15 14),.inl ((0,5),(8,14),C8RimCover.word 5 6 7 8 14 15 16 0)]),
  ([(2,11),(2,5)],[.inl ((2,11),(2,5),C8RimCover.word 5 6 7 8 9 10 11 2)]),
  ([(3,12),(4,7)],[.inl ((3,12),(4,7),C8RimCover.word 3 4 7 8 9 10 11 12)]),
  ([(4,16),(6,12)],[.inl ((4,16),(6,12),C8RimCover.word 4 5 6 12 13 14 15 16)]),
  ([(0,11),(10,12)],[.inl ((0,11),(10,12),C8RimCover.word 10 11 0 16 15 14 13 12)]),
  ([(9,13),(12,16)],[.inl ((9,13),(12,16),C8RimCover.word 9 10 11 12 16 15 14 13)]),
  ([(7,13),(3,15)],[.inl ((7,13),(3,15),C8RimCover.word 3 4 5 6 7 13 14 15)]),
  ([(1,15),(1,9)],[.inl ((1,15),(1,9),C8RimCover.word 9 10 11 12 13 14 15 1)]),
  ([(0,8),(8,11)],[.inl ((0,8),(8,11),C8RimCover.word 11 12 13 14 15 16 0 8)]),
  ([(5,8)],[]),
  ([(8,12)],[]),
  ([(2,8)],[]),
  ([(0,3)],[]),
  ([(6,9)],[]),
  ([(2,13)],[]),
  ([(1,14)],[]),
  ([(3,6)],[]),
  ([(2,16)],[]),
  ([(7,11)],[]),
  ([(1,7)],[]),
  ([(9,11)],[]),
  ([(1,12)],[]),
  ([(1,4)],[]),
  ([(0,13)],[]),
  ([(7,10)],[]),
  ([(8,10)],[]),
]⟩
private theorem check18 : C8AdaptiveRimCover.Checked p18 cover18 43 := by
  constructor <;> decide +kernel

private def p19 : List (Fin 17) := [0,2,7,9,14]
private def cover19 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨0,7,(0,2),0,false,true⟩,⟨2,14,(0,4),2,false,false⟩,⟨7,14,(0,5),2,true,false⟩,⟨2,9,(0,6),2,true,true⟩,⟨7,14,(0,9),2,false,false⟩,⟨9,14,(0,11),2,false,false⟩,⟨2,9,(0,12),2,true,false⟩,⟨0,9,(0,14),0,false,false⟩,⟨2,14,(1,3),1,false,false⟩,⟨2,9,(1,5),1,true,true⟩,⟨7,14,(1,6),1,true,false⟩,⟨9,14,(1,10),1,false,false⟩,⟨2,9,(1,13),1,true,false⟩,⟨2,9,(2,4),0,false,true⟩,⟨0,9,(2,6),2,false,true⟩,⟨7,14,(2,7),0,false,false⟩,⟨0,7,(2,10),2,false,false⟩,⟨0,14,(2,11),2,false,true⟩,⟨7,14,(2,14),5,true,false⟩,⟨2,9,(3,5),1,false,true⟩,⟨0,9,(3,7),3,false,true⟩,⟨7,9,(3,8),4,true,true⟩,⟨0,7,(3,9),3,false,false⟩,⟨2,7,(3,11),1,false,false⟩,⟨0,14,(3,12),3,false,true⟩,⟨7,14,(3,15),4,true,false⟩,⟨0,14,(3,16),3,false,false⟩,⟨2,9,(4,6),2,false,true⟩,⟨0,9,(4,8),4,false,true⟩,⟨2,7,(4,10),2,false,false⟩,⟨7,14,(4,12),3,true,true⟩,⟨0,14,(4,13),4,false,true⟩,⟨0,14,(4,15),4,false,false⟩,⟨7,14,(4,16),3,true,false⟩,⟨2,9,(5,7),3,false,true⟩,⟨2,7,(5,9),3,false,false⟩,⟨7,14,(5,11),2,true,true⟩,⟨9,14,(5,13),4,true,true⟩,⟨0,14,(5,14),5,false,false⟩,⟨2,14,(5,16),3,false,false⟩,⟨2,9,(6,8),4,false,true⟩,⟨7,14,(6,10),1,true,true⟩,⟨9,14,(6,12),3,true,true⟩,⟨2,14,(6,15),4,false,false⟩,⟨7,14,(7,9),0,false,true⟩,⟨9,14,(7,11),2,true,true⟩,⟨0,7,(7,12),5,true,false⟩,⟨2,9,(7,16),3,true,true⟩,⟨9,14,(8,10),1,true,true⟩,⟨7,9,(8,13),1,false,false⟩,⟨7,14,(9,11),2,false,true⟩,⟨0,9,(9,12),5,true,false⟩,⟨2,9,(9,14),5,true,false⟩,⟨7,14,(10,12),3,false,true⟩,⟨0,9,(10,13),4,true,false⟩,⟨2,9,(10,15),4,true,false⟩,⟨7,14,(10,16),3,false,false⟩,⟨7,14,(11,13),4,false,true⟩,⟨0,9,(11,14),3,true,false⟩,⟨7,14,(11,15),4,false,false⟩,⟨2,9,(11,16),3,true,false⟩,⟨7,14,(12,14),5,false,false⟩,⟨0,9,(12,15),2,true,false⟩,⟨9,14,(12,16),3,false,false⟩,⟨9,14,(13,15),4,false,false⟩,⟨0,9,(13,16),1,true,false⟩],[
  ([(8,12)],[]),
  ([(2,15)],[]),
  ([(7,10)],[]),
  ([(1,14)],[]),
  ([(1,7)],[]),
  ([(1,16)],[]),
  ([(0,15)],[]),
  ([(8,14)],[]),
  ([(6,9)],[]),
  ([(7,13)],[]),
  ([(9,13)],[]),
  ([(2,8)],[]),
  ([(1,9),(1,15)],[.inl ((1,9),(1,15),C8RimCover.word 9 10 11 12 13 14 15 1)]),
  ([(5,8),(8,16)],[.inl ((5,8),(8,16),C8RimCover.word 16 0 1 2 3 4 5 8)]),
  ([(0,8),(8,11)],[.inl ((0,8),(8,11),C8RimCover.word 11 12 13 14 15 16 0 8)]),
  ([(14,16),(9,15)],[.inl ((14,16),(9,15),C8RimCover.word 9 10 11 12 13 14 16 15)]),
  ([(0,13),(10,14)],[.inl ((0,13),(10,14),C8RimCover.word 10 11 12 13 0 16 15 14)]),
  ([(0,3),(6,14)],[.inl ((0,3),(6,14),C8RimCover.word 3 4 5 6 14 15 16 0)]),
  ([(1,4),(7,15)],[.inl ((1,4),(7,15),C8RimCover.word 4 5 6 7 15 16 0 1)]),
  ([(2,16)],[]),
  ([(4,7),(6,11)],[.inl ((4,7),(6,11),C8RimCover.word 4 5 6 11 10 9 8 7)]),
  ([(3,6),(5,10)],[.inl ((3,6),(5,10),C8RimCover.word 3 4 5 10 9 8 7 6)]),
  ([(2,5),(4,9)],[.inl ((2,5),(4,9),C8RimCover.word 2 3 4 9 8 7 6 5)]),
  ([(2,13)],[]),
  ([(3,14)],[]),
  ([(1,12)],[]),
]⟩
private theorem check19 : C8AdaptiveRimCover.Checked p19 cover19 43 := by
  constructor <;> decide +kernel

private def p20 : List (Fin 17) := [0,2,7,10,12]
private def cover20 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨2,12,(0,2),0,false,false⟩,⟨2,7,(0,4),2,true,true⟩,⟨0,10,(0,5),0,false,true⟩,⟨2,12,(0,9),2,true,true⟩,⟨0,7,(0,12),0,false,false⟩,⟨2,10,(0,13),2,true,false⟩,⟨2,12,(0,15),2,true,false⟩,⟨2,7,(1,3),1,true,true⟩,⟨2,10,(1,6),1,true,true⟩,⟨0,2,(1,13),4,true,true⟩,⟨2,10,(1,14),1,true,false⟩,⟨2,12,(1,16),1,true,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨2,10,(2,5),0,false,true⟩,⟨2,12,(2,7),0,false,true⟩,⟨7,10,(2,10),5,true,false⟩,⟨0,10,(2,13),2,false,false⟩,⟨2,10,(2,15),0,false,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨2,10,(3,6),1,false,true⟩,⟨2,12,(3,8),1,false,true⟩,⟨7,10,(3,9),4,true,true⟩,⟨7,12,(3,11),4,true,true⟩,⟨0,10,(3,12),3,false,false⟩,⟨2,10,(3,14),1,false,false⟩,⟨2,12,(3,16),1,false,false⟩,⟨0,7,(4,6),4,false,true⟩,⟨2,10,(4,7),2,false,true⟩,⟨7,10,(4,8),3,true,true⟩,⟨2,12,(4,9),2,false,true⟩,⟨7,12,(4,10),3,true,true⟩,⟨7,10,(4,12),3,true,false⟩,⟨2,10,(4,13),2,false,false⟩,⟨2,12,(4,15),2,false,false⟩,⟨0,7,(5,7),5,false,false⟩,⟨2,10,(5,8),3,false,true⟩,⟨7,12,(5,9),2,true,true⟩,⟨2,12,(5,10),3,false,true⟩,⟨7,10,(5,13),2,true,false⟩,⟨2,12,(5,14),3,false,false⟩,⟨2,7,(5,16),3,true,true⟩,⟨7,12,(6,8),1,true,true⟩,⟨2,10,(6,9),4,false,true⟩,⟨10,12,(6,11),4,true,true⟩,⟨7,10,(6,14),1,true,false⟩,⟨2,7,(6,15),4,true,true⟩,⟨2,10,(7,10),5,false,false⟩,⟨2,12,(7,12),5,false,false⟩,⟨7,10,(7,15),0,false,false⟩,⟨0,7,(8,13),4,true,false⟩,⟨7,10,(8,14),1,false,false⟩,⟨7,12,(8,16),1,false,false⟩,⟨7,10,(9,13),2,false,false⟩,⟨0,7,(9,14),3,true,false⟩,⟨7,12,(9,15),2,false,false⟩,⟨0,10,(10,12),5,true,false⟩,⟨7,12,(10,14),3,false,false⟩,⟨0,7,(10,15),2,true,false⟩,⟨2,12,(10,16),3,true,true⟩,⟨7,12,(11,13),4,false,false⟩,⟨2,12,(11,15),4,true,true⟩,⟨10,12,(11,16),1,false,false⟩,⟨2,12,(12,14),5,true,false⟩,⟨2,10,(12,16),3,true,false⟩,⟨2,12,(13,15),4,true,false⟩,⟨2,12,(14,16),3,true,false⟩],[
  ([(1,9),(2,14),(12,15)],[.inl ((1,9),(2,14),C8RimCover.word 1 2 14 13 12 11 10 9),.inl ((1,9),(12,15),C8RimCover.word 9 10 11 12 15 16 0 1),.inl ((2,14),(12,15),C8RimCover.word 12 13 14 2 1 0 16 15)]),
  ([(0,8),(11,14)],[.inl ((0,8),(11,14),C8RimCover.word 8 9 10 11 14 15 16 0)]),
  ([(7,16),(10,13)],[.inl ((7,16),(10,13),C8RimCover.word 7 8 9 10 13 14 15 16)]),
  ([(5,11),(3,15)],[.inl ((5,11),(3,15),C8RimCover.word 3 4 5 11 12 13 14 15)]),
  ([(4,16),(6,12)],[.inl ((4,16),(6,12),C8RimCover.word 4 5 6 12 13 14 15 16)]),
  ([(6,10),(3,7)],[.inl ((6,10),(3,7),C8RimCover.word 3 4 5 6 10 9 8 7)]),
  ([(8,11),(2,11)],[.inl ((8,11),(2,11),C8RimCover.word 2 3 4 5 6 7 8 11)]),
  ([(7,9),(2,8)],[.inl ((7,9),(2,8),C8RimCover.word 2 3 4 5 6 7 9 8)]),
  ([(1,4),(1,10)],[.inl ((1,4),(1,10),C8RimCover.word 4 5 6 7 8 9 10 1)]),
  ([(7,11)],[]),
  ([(9,12)],[]),
  ([(1,12)],[]),
  ([(0,3)],[]),
  ([(7,13)],[]),
  ([(1,15)],[]),
  ([(1,7)],[]),
  ([(2,16)],[]),
  ([(2,6)],[]),
  ([(8,12)],[]),
  ([(0,14)],[]),
  ([(13,16)],[]),
  ([(1,5)],[]),
  ([(9,11)],[]),
  ([(0,11)],[]),
  ([(0,6)],[]),
  ([(8,10)],[]),
]⟩
private theorem check20 : C8AdaptiveRimCover.Checked p20 cover20 43 := by
  constructor <;> decide +kernel

private def p23 : List (Fin 17) := [0,2,7,12,14]
private def cover23 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨2,12,(0,2),0,false,false⟩,⟨2,14,(0,4),2,false,false⟩,⟨7,14,(0,5),2,true,false⟩,⟨7,14,(0,9),2,false,false⟩,⟨2,14,(0,11),2,true,true⟩,⟨0,7,(0,12),0,false,false⟩,⟨2,12,(0,15),2,true,false⟩,⟨2,14,(1,3),1,false,false⟩,⟨7,14,(1,6),1,true,false⟩,⟨2,14,(1,10),1,true,true⟩,⟨12,14,(1,13),1,false,false⟩,⟨2,12,(1,16),1,true,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨7,14,(2,7),0,false,false⟩,⟨0,7,(2,10),2,false,false⟩,⟨0,14,(2,11),2,false,true⟩,⟨7,14,(2,14),5,true,false⟩,⟨0,12,(2,15),2,false,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨2,12,(3,8),1,false,true⟩,⟨0,7,(3,9),3,false,false⟩,⟨7,12,(3,11),4,true,true⟩,⟨0,14,(3,12),3,false,true⟩,⟨0,12,(3,14),3,false,false⟩,⟨7,14,(3,15),4,true,false⟩,⟨2,12,(3,16),1,false,false⟩,⟨0,7,(4,6),4,false,true⟩,⟨0,7,(4,8),4,false,false⟩,⟨2,12,(4,9),2,false,true⟩,⟨7,12,(4,10),3,true,true⟩,⟨7,14,(4,12),3,true,true⟩,⟨0,14,(4,13),4,false,true⟩,⟨2,12,(4,15),2,false,false⟩,⟨7,14,(4,16),3,true,false⟩,⟨0,7,(5,7),5,false,false⟩,⟨7,12,(5,9),2,true,true⟩,⟨2,12,(5,10),3,false,true⟩,⟨7,14,(5,11),2,true,true⟩,⟨2,12,(5,14),3,false,false⟩,⟨2,14,(5,16),3,false,false⟩,⟨7,12,(6,8),1,true,true⟩,⟨7,14,(6,10),1,true,true⟩,⟨2,12,(6,11),4,false,true⟩,⟨2,14,(6,15),4,false,false⟩,⟨7,14,(7,9),0,false,true⟩,⟨2,12,(7,12),5,false,false⟩,⟨7,14,(8,10),1,false,true⟩,⟨12,14,(8,13),4,true,true⟩,⟨7,12,(8,16),1,false,false⟩,⟨7,14,(9,11),2,false,true⟩,⟨0,7,(9,14),3,true,false⟩,⟨7,12,(9,15),2,false,false⟩,⟨7,14,(10,12),3,false,true⟩,⟨7,12,(10,14),3,false,false⟩,⟨0,7,(10,15),2,true,false⟩,⟨7,14,(10,16),3,false,false⟩,⟨7,14,(11,13),4,false,true⟩,⟨7,14,(11,15),4,false,false⟩,⟨0,7,(11,16),1,true,false⟩,⟨7,14,(12,14),5,false,false⟩,⟨2,14,(12,16),3,true,true⟩,⟨2,14,(13,15),4,true,true⟩,⟨2,12,(14,16),3,true,false⟩],[
  ([(5,13),(7,15),(1,4),(1,15),(1,12),(2,8)],[.inr ((5,13),(7,15),C8AdaptiveRow.word 12 13 5 6 7 15 14),.inl ((5,13),(1,4),C8RimCover.word 4 5 13 14 15 16 0 1),.inl ((5,13),(1,15),C8RimCover.word 1 2 3 4 5 13 14 15),.inr ((5,13),(1,12),C8AdaptiveRow.word 0 1 12 13 5 6 7),.inr ((5,13),(2,8),C8AdaptiveRow.word 2 8 7 6 5 13 12),.inl ((7,15),(1,4),C8RimCover.word 4 5 6 7 15 16 0 1),.inl ((7,15),(1,15),C8RimCover.word 1 2 3 4 5 6 7 15),.inr ((7,15),(1,12),C8AdaptiveRow.word 0 1 12 13 14 15 7),.inr ((7,15),(2,8),C8AdaptiveRow.word 0 1 2 8 7 15 14),.inr ((1,4),(1,15),C8AdaptiveRow.word 0 16 15 1 4 3 2),.inr ((1,4),(1,12),C8AdaptiveRow.word 2 3 4 1 12 13 14),.inr ((1,4),(2,8),C8AdaptiveRow.word 0 1 4 3 2 8 7),.inr ((1,15),(1,12),C8AdaptiveRow.word 0 16 15 1 12 13 14),.inr ((1,15),(2,8),C8AdaptiveRow.word 0 16 15 1 2 8 7),.inr ((1,12),(2,8),C8AdaptiveRow.word 7 8 2 1 12 13 14)]),
  ([(1,9),(7,16),(13,16),(10,13),(2,13),(8,12)],[.inr ((1,9),(7,16),C8AdaptiveRow.word 0 16 7 8 9 1 2),.inl ((1,9),(13,16),C8RimCover.word 9 10 11 12 13 16 0 1),.inl ((1,9),(10,13),C8RimCover.word 9 10 13 14 15 16 0 1),.inr ((1,9),(2,13),C8AdaptiveRow.word 7 8 9 1 2 13 12),.inr ((1,9),(8,12),C8AdaptiveRow.word 0 1 9 8 12 13 14),.inl ((7,16),(13,16),C8RimCover.word 7 8 9 10 11 12 13 16),.inl ((7,16),(10,13),C8RimCover.word 7 8 9 10 13 14 15 16),.inr ((7,16),(2,13),C8AdaptiveRow.word 7 16 0 1 2 13 12),.inr ((7,16),(8,12),C8AdaptiveRow.word 0 16 7 8 12 13 14),.inr ((13,16),(10,13),C8AdaptiveRow.word 0 16 13 10 9 8 7),.inr ((13,16),(2,13),C8AdaptiveRow.word 0 1 2 13 16 15 14),.inr ((13,16),(8,12),C8AdaptiveRow.word 7 8 12 13 16 15 14),.inr ((10,13),(2,13),C8AdaptiveRow.word 0 1 2 13 10 11 12),.inr ((10,13),(8,12),C8AdaptiveRow.word 7 8 12 11 10 13 14),.inr ((2,13),(8,12),C8AdaptiveRow.word 0 1 2 13 12 8 7)]),
  ([(0,8),(9,13),(8,11),(0,14),(11,14)],[.inr ((0,8),(9,13),C8AdaptiveRow.word 2 1 0 8 9 13 12),.inl ((0,8),(8,11),C8RimCover.word 11 12 13 14 15 16 0 8),.inl ((0,8),(0,14),C8RimCover.word 8 9 10 11 12 13 14 0),.inl ((0,8),(11,14),C8RimCover.word 8 9 10 11 14 15 16 0),.inr ((9,13),(8,11),C8AdaptiveRow.word 7 8 11 10 9 13 12),.inr ((9,13),(0,14),C8AdaptiveRow.word 0 14 13 9 10 11 12),.inr ((9,13),(11,14),C8AdaptiveRow.word 7 8 9 13 12 11 14),.inr ((8,11),(0,14),C8AdaptiveRow.word 0 14 13 12 11 8 7),.inr ((8,11),(11,14),C8AdaptiveRow.word 0 16 15 14 11 8 7),.inr ((0,14),(11,14),C8AdaptiveRow.word 0 14 11 10 9 8 7)]),
  ([(1,5),(3,7),(0,13),(6,12)],[.inr ((1,5),(3,7),C8AdaptiveRow.word 0 1 5 6 7 3 2),.inr ((1,5),(0,13),C8AdaptiveRow.word 7 6 5 1 0 13 12),.inr ((1,5),(6,12),C8AdaptiveRow.word 0 1 5 6 12 13 14),.inr ((3,7),(0,13),C8AdaptiveRow.word 7 3 2 1 0 13 12),.inr ((3,7),(6,12),C8AdaptiveRow.word 0 1 2 3 7 6 12),.inr ((0,13),(6,12),C8AdaptiveRow.word 2 1 0 13 12 6 7)]),
  ([(6,14),(0,6),(2,5),(6,9)],[.inr ((6,14),(0,6),C8AdaptiveRow.word 2 1 0 6 14 13 12),.inl ((6,14),(2,5),C8RimCover.word 5 6 14 15 16 0 1 2),.inr ((6,14),(6,9),C8AdaptiveRow.word 7 8 9 6 14 13 12),.inr ((0,6),(2,5),C8AdaptiveRow.word 2 5 6 0 16 15 14),.inr ((0,6),(6,9),C8AdaptiveRow.word 2 1 0 6 9 8 7),.inr ((2,5),(6,9),C8AdaptiveRow.word 2 5 6 9 10 11 12)]),
  ([(2,6),(1,14),(7,11)],[.inr ((2,6),(1,14),C8AdaptiveRow.word 7 6 2 1 14 13 12),.inr ((2,6),(7,11),C8AdaptiveRow.word 0 1 2 6 7 11 12),.inr ((1,14),(7,11),C8AdaptiveRow.word 0 1 14 13 12 11 7)]),
  ([(9,12),(8,14),(5,8)],[.inr ((9,12),(8,14),C8AdaptiveRow.word 0 16 15 14 8 9 12),.inr ((9,12),(5,8),C8AdaptiveRow.word 2 3 4 5 8 9 12),.inr ((8,14),(5,8),C8AdaptiveRow.word 7 6 5 8 14 13 12)]),
  ([(4,7),(2,16)],[.inr ((4,7),(2,16),C8AdaptiveRow.word 7 4 3 2 16 15 14)]),
  ([(3,6),(0,3)],[.inr ((3,6),(0,3),C8AdaptiveRow.word 7 6 3 0 16 15 14)]),
  ([(7,10),(12,15)],[.inr ((7,10),(12,15),C8AdaptiveRow.word 0 16 15 12 11 10 7)]),
  ([(7,13)],[]),
  ([(1,7)],[]),
]⟩
private theorem check23 : C8AdaptiveRimCover.Checked p23 cover23 43 := by
  constructor <;> decide +kernel

private def p24 : List (Fin 17) := [0,2,7,12,15]
private def cover24 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨2,12,(0,2),0,false,false⟩,⟨7,15,(0,4),3,true,false⟩,⟨2,15,(0,5),3,false,false⟩,⟨12,15,(0,9),3,true,false⟩,⟨2,15,(0,12),2,true,true⟩,⟨2,12,(0,15),2,true,false⟩,⟨2,7,(1,3),1,true,true⟩,⟨2,15,(1,4),2,false,false⟩,⟨7,15,(1,5),2,true,false⟩,⟨0,2,(1,6),1,false,false⟩,⟨7,15,(1,9),2,false,false⟩,⟨12,15,(1,10),2,true,false⟩,⟨0,2,(1,13),4,true,true⟩,⟨12,15,(1,14),2,false,false⟩,⟨2,12,(1,16),1,true,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨7,15,(2,6),1,true,false⟩,⟨2,12,(2,7),0,false,true⟩,⟨7,15,(2,8),1,false,false⟩,⟨2,15,(2,10),0,false,true⟩,⟨12,15,(2,11),1,true,false⟩,⟨12,15,(2,13),1,false,false⟩,⟨7,15,(2,15),5,true,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨7,15,(3,7),0,false,false⟩,⟨2,12,(3,8),1,false,true⟩,⟨0,7,(3,9),3,false,false⟩,⟨7,12,(3,11),4,true,true⟩,⟨12,15,(3,12),0,false,false⟩,⟨7,15,(3,14),4,true,true⟩,⟨7,15,(3,16),4,true,false⟩,⟨0,7,(4,6),4,false,true⟩,⟨0,7,(4,8),4,false,false⟩,⟨2,12,(4,9),2,false,true⟩,⟨7,12,(4,10),3,true,true⟩,⟨2,15,(4,12),2,false,true⟩,⟨7,15,(4,13),3,true,true⟩,⟨2,12,(4,15),2,false,false⟩,⟨0,15,(4,16),4,false,false⟩,⟨0,7,(5,7),5,false,false⟩,⟨7,12,(5,9),2,true,true⟩,⟨2,12,(5,10),3,false,true⟩,⟨2,15,(5,13),3,false,true⟩,⟨2,12,(5,14),3,false,false⟩,⟨2,7,(5,16),3,true,true⟩,⟨7,12,(6,8),1,true,true⟩,⟨7,15,(6,11),1,true,true⟩,⟨2,15,(6,14),4,false,true⟩,⟨2,7,(6,15),4,true,true⟩,⟨7,15,(7,10),0,false,true⟩,⟨2,12,(7,12),5,false,false⟩,⟨12,15,(7,15),5,true,false⟩,⟨7,15,(8,11),1,false,true⟩,⟨0,7,(8,13),4,true,false⟩,⟨12,15,(8,14),4,true,true⟩,⟨12,15,(8,16),4,true,false⟩,⟨7,15,(9,12),2,false,true⟩,⟨12,15,(9,13),3,true,true⟩,⟨0,7,(9,14),3,true,false⟩,⟨7,12,(9,15),2,false,false⟩,⟨7,15,(10,13),3,false,true⟩,⟨7,12,(10,14),3,false,false⟩,⟨0,7,(10,15),2,true,false⟩,⟨2,12,(10,16),3,true,true⟩,⟨7,12,(11,13),4,false,false⟩,⟨7,15,(11,14),4,false,true⟩,⟨2,12,(11,15),4,true,true⟩,⟨7,15,(11,16),4,false,false⟩,⟨2,12,(12,14),5,true,false⟩,⟨7,15,(12,15),5,false,false⟩,⟨2,12,(13,15),4,true,false⟩,⟨2,15,(13,16),3,true,true⟩,⟨2,12,(14,16),3,true,false⟩],[
  ([(3,15),(6,12)],[.inl ((3,15),(6,12),C8RimCover.word 3 4 5 6 12 13 14 15)]),
  ([(10,12),(5,11)],[.inl ((10,12),(5,11),C8RimCover.word 5 6 7 8 9 10 12 11)]),
  ([(7,13),(2,14)],[.inl ((7,13),(2,14),C8RimCover.word 2 3 4 5 6 7 13 14)]),
  ([(0,8),(0,14)],[.inl ((0,8),(0,14),C8RimCover.word 8 9 10 11 12 13 14 0)]),
  ([(0,11)],[]),
  ([(9,11)],[]),
  ([(6,9)],[]),
  ([(3,6)],[]),
  ([(2,5)],[]),
  ([(5,8)],[]),
  ([(0,13)],[]),
  ([(2,16)],[]),
  ([(7,16)],[]),
  ([(1,15)],[]),
  ([(12,16)],[]),
  ([(0,3)],[]),
  ([(1,12)],[]),
  ([(7,11)],[]),
  ([(8,10)],[]),
  ([(4,7)],[]),
  ([(0,6)],[]),
  ([(6,10)],[]),
  ([(7,9)],[]),
  ([(1,7)],[]),
  ([(8,12)],[]),
]⟩
private theorem check24 : C8AdaptiveRimCover.Checked p24 cover24 43 := by
  constructor <;> decide +kernel

private def p25 : List (Fin 17) := [0,2,9,12,14]
private def cover25 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨2,12,(0,2),0,false,false⟩,⟨2,14,(0,4),2,false,false⟩,⟨2,9,(0,6),2,true,true⟩,⟨9,12,(0,9),0,false,false⟩,⟨9,14,(0,11),2,false,false⟩,⟨2,9,(0,12),2,true,false⟩,⟨0,9,(0,14),0,false,false⟩,⟨2,12,(0,15),2,true,false⟩,⟨2,14,(1,3),1,false,false⟩,⟨2,9,(1,5),1,true,true⟩,⟨0,2,(1,6),1,false,false⟩,⟨9,14,(1,10),1,false,false⟩,⟨12,14,(1,13),1,false,false⟩,⟨2,12,(1,16),1,true,false⟩,⟨2,9,(2,4),0,false,true⟩,⟨0,9,(2,6),2,false,true⟩,⟨2,12,(2,7),0,false,true⟩,⟨0,14,(2,11),2,false,true⟩,⟨2,9,(2,14),0,false,false⟩,⟨0,12,(2,15),2,false,false⟩,⟨2,9,(3,5),1,false,true⟩,⟨0,9,(3,7),3,false,true⟩,⟨2,12,(3,8),1,false,true⟩,⟨0,9,(3,11),3,false,false⟩,⟨0,14,(3,12),3,false,true⟩,⟨0,12,(3,14),3,false,false⟩,⟨2,12,(3,16),1,false,false⟩,⟨2,9,(4,6),2,false,true⟩,⟨0,9,(4,8),4,false,true⟩,⟨2,12,(4,9),2,false,true⟩,⟨0,9,(4,10),4,false,false⟩,⟨9,12,(4,12),5,true,false⟩,⟨0,14,(4,13),4,false,true⟩,⟨2,12,(4,15),2,false,false⟩,⟨2,9,(5,7),3,false,true⟩,⟨0,9,(5,9),5,false,false⟩,⟨2,12,(5,10),3,false,true⟩,⟨9,12,(5,11),4,true,true⟩,⟨9,14,(5,13),4,true,true⟩,⟨2,12,(5,14),3,false,false⟩,⟨2,14,(5,16),3,false,false⟩,⟨2,9,(6,8),4,false,true⟩,⟨9,12,(6,10),3,true,true⟩,⟨2,12,(6,11),4,false,true⟩,⟨9,14,(6,12),3,true,true⟩,⟨9,12,(6,14),3,true,false⟩,⟨2,14,(6,15),4,false,false⟩,⟨2,9,(7,9),5,false,false⟩,⟨9,14,(7,11),2,true,true⟩,⟨2,12,(7,12),5,false,false⟩,⟨9,12,(7,15),2,true,false⟩,⟨2,9,(7,16),3,true,true⟩,⟨9,14,(8,10),1,true,true⟩,⟨12,14,(8,13),4,true,true⟩,⟨9,12,(8,16),1,true,false⟩,⟨0,9,(9,12),5,true,false⟩,⟨2,9,(9,14),5,true,false⟩,⟨0,12,(9,15),2,true,true⟩,⟨0,9,(10,13),4,true,false⟩,⟨0,12,(10,14),3,true,true⟩,⟨2,9,(10,15),4,true,false⟩,⟨9,12,(10,16),1,false,false⟩,⟨0,12,(11,13),4,true,true⟩,⟨0,9,(11,14),3,true,false⟩,⟨9,12,(11,15),2,false,false⟩,⟨2,9,(11,16),3,true,false⟩,⟨2,12,(12,14),5,true,false⟩,⟨0,9,(12,15),2,true,false⟩,⟨9,14,(12,16),3,false,false⟩,⟨9,14,(13,15),4,false,false⟩,⟨0,9,(13,16),1,true,false⟩,⟨2,12,(14,16),3,true,false⟩],[
  ([(2,13)],[]),
  ([(1,14)],[]),
  ([(1,7)],[]),
  ([(5,8)],[]),
  ([(0,3)],[]),
  ([(6,9)],[]),
  ([(1,4)],[]),
  ([(9,13)],[]),
  ([(7,10)],[]),
  ([(2,8)],[]),
  ([(0,13)],[]),
  ([(10,12)],[]),
  ([(8,12)],[]),
  ([(9,11)],[]),
  ([(1,12)],[]),
  ([(1,9),(1,15)],[.inl ((1,9),(1,15),C8RimCover.word 9 10 11 12 13 14 15 1)]),
  ([(4,7),(0,5)],[.inl ((4,7),(0,5),C8RimCover.word 0 1 2 3 4 7 6 5)]),
  ([(3,6),(4,16)],[.inl ((3,6),(4,16),C8RimCover.word 4 5 6 3 2 1 0 16)]),
  ([(2,5),(3,15)],[.inl ((2,5),(3,15),C8RimCover.word 3 4 5 2 1 0 16 15)]),
  ([(7,13)],[]),
  ([(3,9)],[]),
  ([(8,14)],[]),
  ([(0,8),(8,11)],[.inl ((0,8),(8,11),C8RimCover.word 11 12 13 14 15 16 0 8)]),
  ([(2,16),(2,10)],[.inl ((2,16),(2,10),C8RimCover.word 10 11 12 13 14 15 16 2)]),
]⟩
private theorem check25 : C8AdaptiveRimCover.Checked p25 cover25 43 := by
  constructor <;> decide +kernel

private def p26 : List (Fin 17) := [0,2,10,12,14]
private def cover26 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨2,12,(0,2),0,false,false⟩,⟨2,14,(0,4),2,false,false⟩,⟨0,10,(0,5),0,false,true⟩,⟨10,14,(0,8),2,true,false⟩,⟨2,12,(0,9),2,true,true⟩,⟨2,14,(0,11),2,true,true⟩,⟨10,14,(0,12),2,false,false⟩,⟨2,10,(0,13),2,true,false⟩,⟨2,12,(0,15),2,true,false⟩,⟨2,14,(1,3),1,false,false⟩,⟨2,10,(1,6),1,true,true⟩,⟨10,14,(1,9),1,true,false⟩,⟨2,14,(1,10),1,true,true⟩,⟨12,14,(1,13),1,false,false⟩,⟨2,10,(1,14),1,true,false⟩,⟨2,12,(1,16),1,true,false⟩,⟨2,10,(2,5),0,false,true⟩,⟨2,12,(2,7),0,false,true⟩,⟨10,14,(2,10),0,false,false⟩,⟨0,14,(2,11),2,false,true⟩,⟨0,10,(2,13),2,false,false⟩,⟨2,10,(2,15),0,false,false⟩,⟨2,10,(3,6),1,false,true⟩,⟨2,12,(3,8),1,false,true⟩,⟨0,14,(3,12),3,false,true⟩,⟨2,10,(3,14),1,false,false⟩,⟨2,12,(3,16),1,false,false⟩,⟨2,10,(4,7),2,false,true⟩,⟨2,12,(4,9),2,false,true⟩,⟨2,10,(4,13),2,false,false⟩,⟨2,12,(4,15),2,false,false⟩,⟨2,10,(5,8),3,false,true⟩,⟨2,12,(5,10),3,false,true⟩,⟨10,14,(5,14),5,true,false⟩,⟨2,14,(5,16),3,false,false⟩,⟨2,10,(6,9),4,false,true⟩,⟨10,12,(6,11),4,true,true⟩,⟨10,14,(6,15),4,true,false⟩,⟨2,10,(7,10),5,false,false⟩,⟨10,14,(7,12),3,true,true⟩,⟨0,10,(7,15),2,true,true⟩,⟨10,14,(7,16),3,true,false⟩,⟨10,14,(8,11),2,true,true⟩,⟨12,14,(8,13),4,true,true⟩,⟨0,10,(8,14),3,true,true⟩,⟨2,10,(8,16),3,true,true⟩,⟨0,10,(9,13),4,true,true⟩,⟨2,10,(9,15),4,true,true⟩,⟨0,10,(10,12),5,true,false⟩,⟨2,10,(10,14),5,true,false⟩,⟨2,12,(10,16),3,true,true⟩,⟨0,12,(11,13),4,true,true⟩,⟨2,12,(11,15),4,true,true⟩,⟨10,12,(11,16),1,false,false⟩,⟨2,12,(12,14),5,true,false⟩,⟨2,14,(12,16),3,true,true⟩,⟨2,14,(13,15),4,true,true⟩,⟨10,14,(13,16),3,false,false⟩,⟨2,12,(14,16),3,true,false⟩],[
  ([(10,13)],[]),
  ([(9,12)],[]),
  ([(1,12)],[]),
  ([(11,14),(3,11)],[.inl ((11,14),(3,11),C8RimCover.word 14 15 16 0 1 2 3 11)]),
  ([(3,5),(4,10)],[.inl ((3,5),(4,10),C8RimCover.word 3 4 10 9 8 7 6 5)]),
  ([(2,4),(3,9)],[.inl ((2,4),(3,9),C8RimCover.word 2 3 9 8 7 6 5 4)]),
  ([(1,5),(4,8)],[.inl ((1,5),(4,8),C8RimCover.word 1 2 3 4 8 7 6 5)]),
  ([(7,11)],[]),
  ([(2,6),(5,9)],[.inl ((2,6),(5,9),C8RimCover.word 2 3 4 5 9 8 7 6)]),
  ([(8,12)],[]),
  ([(12,15),(2,14)],[.inl ((12,15),(2,14),C8RimCover.word 12 13 14 2 1 0 16 15)]),
  ([(4,6),(5,11)],[.inl ((4,6),(5,11),C8RimCover.word 4 5 11 10 9 8 7 6)]),
  ([(6,10),(3,7)],[.inl ((6,10),(3,7),C8RimCover.word 3 4 5 6 10 9 8 7)]),
  ([(3,15),(6,12)],[.inl ((3,15),(6,12),C8RimCover.word 3 4 5 6 12 13 14 15)]),
  ([(7,13),(4,16)],[.inl ((7,13),(4,16),C8RimCover.word 4 5 6 7 13 14 15 16)]),
  ([(1,4),(4,12)],[.inl ((1,4),(4,12),C8RimCover.word 12 13 14 15 16 0 1 4)]),
  ([(8,10),(6,14)],[.inl ((8,10),(6,14),C8RimCover.word 6 7 8 10 11 12 13 14)]),
  ([(0,3),(5,13)],[.inl ((0,3),(5,13),C8RimCover.word 3 4 5 13 14 15 16 0)]),
  ([(9,11)],[]),
  ([(2,16)],[]),
  ([(1,15)],[]),
  ([(0,14),(10,15)],[.inl ((0,14),(10,15),C8RimCover.word 10 11 12 13 14 0 16 15)]),
  ([(6,8),(1,7)],[.inl ((6,8),(1,7),C8RimCover.word 1 2 3 4 5 6 8 7)]),
  ([(5,7),(0,6)],[.inl ((5,7),(0,6),C8RimCover.word 0 1 2 3 4 5 7 6)]),
  ([(9,14),(2,8)],[.inl ((9,14),(2,8),C8RimCover.word 8 9 14 15 16 0 1 2)]),
  ([(7,9)],[]),
]⟩
private theorem check26 : C8AdaptiveRimCover.Checked p26 cover26 43 := by
  constructor <;> decide +kernel

private def p27 : List (Fin 17) := [0,2,10,12,15]
private def cover27 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨2,12,(0,2),0,false,false⟩,⟨2,15,(0,5),3,false,false⟩,⟨12,15,(0,9),3,true,false⟩,⟨2,15,(0,12),2,true,true⟩,⟨10,15,(0,13),3,false,false⟩,⟨2,12,(0,15),2,true,false⟩,⟨2,15,(1,4),2,false,false⟩,⟨2,10,(1,6),1,true,true⟩,⟨12,15,(1,10),2,true,false⟩,⟨10,15,(1,12),2,false,false⟩,⟨0,2,(1,13),4,true,true⟩,⟨12,15,(1,14),2,false,false⟩,⟨2,12,(1,16),1,true,false⟩,⟨2,10,(2,5),0,false,true⟩,⟨2,12,(2,7),0,false,true⟩,⟨2,15,(2,10),0,false,true⟩,⟨12,15,(2,11),1,true,false⟩,⟨12,15,(2,13),1,false,false⟩,⟨2,10,(2,15),0,false,false⟩,⟨2,10,(3,6),1,false,true⟩,⟨2,12,(3,8),1,false,true⟩,⟨2,15,(3,11),1,false,true⟩,⟨12,15,(3,12),0,false,false⟩,⟨2,10,(3,14),1,false,false⟩,⟨2,12,(3,16),1,false,false⟩,⟨2,10,(4,7),2,false,true⟩,⟨2,12,(4,9),2,false,true⟩,⟨2,15,(4,12),2,false,true⟩,⟨2,10,(4,13),2,false,false⟩,⟨2,12,(4,15),2,false,false⟩,⟨0,15,(4,16),4,false,false⟩,⟨2,10,(5,8),3,false,true⟩,⟨2,12,(5,10),3,false,true⟩,⟨2,15,(5,13),3,false,true⟩,⟨2,12,(5,14),3,false,false⟩,⟨2,10,(6,9),4,false,true⟩,⟨10,12,(6,11),4,true,true⟩,⟨10,15,(6,14),4,true,true⟩,⟨2,10,(7,10),5,false,false⟩,⟨2,12,(7,12),5,false,false⟩,⟨10,15,(7,13),3,true,true⟩,⟨12,15,(7,15),5,true,false⟩,⟨10,15,(8,12),2,true,true⟩,⟨12,15,(8,14),4,true,true⟩,⟨12,15,(8,16),4,true,false⟩,⟨10,15,(9,11),1,true,true⟩,⟨12,15,(9,13),3,true,true⟩,⟨2,10,(9,15),4,true,true⟩,⟨0,10,(10,12),5,true,false⟩,⟨2,10,(10,14),5,true,false⟩,⟨2,12,(10,16),3,true,true⟩,⟨0,12,(11,13),4,true,true⟩,⟨2,12,(11,15),4,true,true⟩,⟨10,12,(11,16),1,false,false⟩,⟨2,12,(12,14),5,true,false⟩,⟨2,10,(12,16),3,true,false⟩,⟨2,12,(13,15),4,true,false⟩,⟨2,15,(13,16),3,true,true⟩,⟨10,15,(14,16),4,false,false⟩],[
  ([(0,3)],[]),
  ([(2,16)],[]),
  ([(0,11)],[]),
  ([(8,10),(3,9)],[.inl ((8,10),(3,9),C8RimCover.word 3 4 5 6 7 8 10 9)]),
  ([(1,5),(4,8)],[.inl ((1,5),(4,8),C8RimCover.word 1 2 3 4 8 7 6 5)]),
  ([(7,11)],[]),
  ([(1,15),(1,9)],[.inl ((1,15),(1,9),C8RimCover.word 9 10 11 12 13 14 15 1)]),
  ([(7,9),(2,8)],[.inl ((7,9),(2,8),C8RimCover.word 2 3 4 5 6 7 9 8)]),
  ([(0,4),(3,7)],[.inl ((0,4),(3,7),C8RimCover.word 0 1 2 3 7 6 5 4)]),
  ([(6,10)],[]),
  ([(6,8),(1,7)],[.inl ((6,8),(1,7),C8RimCover.word 1 2 3 4 5 6 8 7)]),
  ([(2,6),(5,9)],[.inl ((2,6),(5,9),C8RimCover.word 2 3 4 5 9 8 7 6)]),
  ([(9,14),(5,16)],[.inl ((9,14),(5,16),C8RimCover.word 5 6 7 8 9 14 15 16)]),
  ([(8,13),(12,15)],[.inl ((8,13),(12,15),C8RimCover.word 8 9 10 11 12 15 14 13)]),
  ([(0,14),(0,8)],[.inl ((0,14),(0,8),C8RimCover.word 8 9 10 11 12 13 14 0)]),
  ([(9,12),(6,15)],[.inl ((9,12),(6,15),C8RimCover.word 6 7 8 9 12 13 14 15)]),
  ([(1,3),(7,16)],[.inl ((1,3),(7,16),C8RimCover.word 3 4 5 6 7 16 0 1)]),
  ([(10,13)],[]),
  ([(11,14)],[]),
  ([(2,4)],[]),
  ([(4,6),(5,11)],[.inl ((4,6),(5,11),C8RimCover.word 4 5 11 10 9 8 7 6)]),
  ([(8,11),(10,15)],[.inl ((8,11),(10,15),C8RimCover.word 8 9 10 15 14 13 12 11)]),
  ([(3,5),(4,10)],[.inl ((3,5),(4,10),C8RimCover.word 3 4 10 9 8 7 6 5)]),
  ([(0,6),(5,7)],[.inl ((0,6),(5,7),C8RimCover.word 0 1 2 3 4 5 7 6)]),
  ([(2,14),(6,12)],[.inl ((2,14),(6,12),C8RimCover.word 2 3 4 5 6 12 13 14)]),
  ([(3,15)],[]),
]⟩
private theorem check27 : C8AdaptiveRimCover.Checked p27 cover27 43 := by
  constructor <;> decide +kernel

private def p28 : List (Fin 17) := [0,3,5,7,10]
private def cover28 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨0,7,(0,2),0,false,true⟩,⟨3,7,(0,5),3,true,true⟩,⟨3,10,(0,8),3,true,true⟩,⟨3,7,(0,9),3,true,false⟩,⟨3,10,(0,12),3,true,false⟩,⟨0,10,(0,15),0,false,false⟩,⟨0,7,(1,3),1,false,true⟩,⟨3,7,(1,4),2,true,true⟩,⟨5,7,(1,6),4,true,true⟩,⟨3,10,(1,7),2,true,true⟩,⟨5,10,(1,9),4,true,true⟩,⟨3,7,(1,10),2,true,false⟩,⟨3,10,(1,13),2,true,false⟩,⟨0,10,(1,14),1,false,false⟩,⟨0,5,(1,16),1,true,true⟩,⟨0,7,(2,4),2,false,true⟩,⟨3,10,(2,6),1,true,true⟩,⟨0,10,(2,7),2,false,true⟩,⟨5,10,(2,8),3,true,true⟩,⟨7,10,(2,10),5,true,false⟩,⟨3,7,(2,11),1,true,false⟩,⟨0,10,(2,13),2,false,false⟩,⟨3,10,(2,14),1,true,false⟩,⟨0,5,(2,15),2,true,true⟩,⟨3,10,(3,5),0,false,true⟩,⟨5,10,(3,7),2,true,true⟩,⟨0,10,(3,8),3,false,true⟩,⟨7,10,(3,9),4,true,true⟩,⟨7,10,(3,11),4,true,false⟩,⟨3,7,(3,12),0,false,false⟩,⟨0,5,(3,14),3,true,true⟩,⟨3,10,(3,15),0,false,false⟩,⟨0,7,(3,16),1,true,true⟩,⟨5,10,(4,6),1,true,true⟩,⟨7,10,(4,8),3,true,true⟩,⟨3,5,(4,9),1,false,false⟩,⟨7,10,(4,12),3,true,false⟩,⟨0,5,(4,13),4,true,true⟩,⟨0,7,(4,15),2,true,true⟩,⟨3,5,(4,16),4,true,true⟩,⟨3,10,(5,7),2,false,true⟩,⟨3,7,(5,10),2,false,false⟩,⟨7,10,(5,13),2,true,false⟩,⟨0,7,(5,14),3,true,true⟩,⟨3,10,(6,8),3,false,true⟩,⟨3,7,(6,9),3,false,false⟩,⟨5,7,(6,11),1,false,false⟩,⟨3,10,(6,12),3,false,false⟩,⟨7,10,(6,14),1,true,false⟩,⟨0,3,(6,15),2,true,false⟩,⟨3,10,(7,9),4,false,true⟩,⟨3,10,(7,11),4,false,false⟩,⟨0,7,(7,12),5,true,false⟩,⟨5,10,(7,13),2,false,false⟩,⟨7,10,(7,15),0,false,false⟩,⟨0,3,(7,16),1,true,false⟩,⟨3,10,(8,10),5,false,false⟩,⟨5,10,(8,12),3,false,false⟩,⟨0,7,(8,13),4,true,false⟩,⟨7,10,(8,14),1,false,false⟩,⟨3,7,(8,16),4,true,false⟩,⟨5,10,(9,11),4,false,false⟩,⟨7,10,(9,13),2,false,false⟩,⟨0,7,(9,14),3,true,false⟩,⟨0,10,(10,12),5,true,false⟩,⟨3,10,(10,15),5,true,false⟩,⟨0,10,(11,13),4,true,false⟩,⟨3,10,(11,16),4,true,false⟩,⟨0,10,(12,14),3,true,false⟩,⟨0,10,(13,15),2,true,false⟩,⟨0,10,(14,16),1,true,false⟩],[
  ([(4,7),(5,9),(7,10),(0,3),(1,5)],[.inr ((4,7),(5,9),C8AdaptiveRow.word 3 4 7 6 5 9 10),.inr ((4,7),(7,10),C8AdaptiveRow.word 0 1 2 3 4 7 10),.inr ((4,7),(0,3),C8AdaptiveRow.word 0 3 4 7 8 9 10),.inr ((4,7),(1,5),C8AdaptiveRow.word 0 1 5 6 7 4 3),.inr ((5,9),(7,10),C8AdaptiveRow.word 3 4 5 9 8 7 10),.inr ((5,9),(0,3),C8AdaptiveRow.word 0 3 4 5 9 8 7),.inr ((5,9),(1,5),C8AdaptiveRow.word 3 2 1 5 9 8 7),.inr ((7,10),(0,3),C8AdaptiveRow.word 0 3 4 5 6 7 10),.inr ((7,10),(1,5),C8AdaptiveRow.word 3 2 1 5 6 7 10),.inr ((0,3),(1,5),C8AdaptiveRow.word 0 3 2 1 5 6 7)]),
  ([(3,6),(5,11)],[.inr ((3,6),(5,11),C8AdaptiveRow.word 7 6 3 4 5 11 10)]),
  ([(5,8),(0,6)],[.inr ((5,8),(0,6),C8AdaptiveRow.word 0 6 7 8 5 4 3)]),
  ([(2,5),(4,10)],[.inr ((2,5),(4,10),C8AdaptiveRow.word 7 6 5 2 3 4 10)]),
  ([(10,16),(6,10)],[.inr ((10,16),(6,10),C8AdaptiveRow.word 0 16 10 6 5 4 3)]),
  ([(0,11),(5,16),(0,4)],[.inr ((0,11),(5,16),C8AdaptiveRow.word 3 4 5 16 0 11 10),.inr ((0,11),(0,4),C8AdaptiveRow.word 7 6 5 4 0 11 10),.inr ((5,16),(0,4),C8AdaptiveRow.word 3 4 0 16 5 6 7)]),
  ([(12,16),(11,14),(0,14),(8,11)],[.inr ((12,16),(11,14),C8AdaptiveRow.word 0 16 12 13 14 11 10),.inr ((12,16),(0,14),C8AdaptiveRow.word 0 14 15 16 12 11 10),.inr ((12,16),(8,11),C8AdaptiveRow.word 0 16 12 11 8 9 10),.inr ((11,14),(0,14),C8AdaptiveRow.word 0 14 11 10 9 8 7),.inr ((11,14),(8,11),C8AdaptiveRow.word 0 16 15 14 11 8 7),.inr ((0,14),(8,11),C8AdaptiveRow.word 0 14 13 12 11 8 7)]),
  ([(11,15),(13,16),(2,16),(10,13)],[.inr ((11,15),(13,16),C8AdaptiveRow.word 0 16 13 14 15 11 10),.inr ((11,15),(2,16),C8AdaptiveRow.word 0 1 2 16 15 11 10),.inr ((11,15),(10,13),C8AdaptiveRow.word 0 16 15 11 12 13 10),.inr ((13,16),(2,16),C8AdaptiveRow.word 3 2 16 13 12 11 10),.inr ((13,16),(10,13),C8AdaptiveRow.word 0 16 13 10 9 8 7),.inr ((2,16),(10,13),C8AdaptiveRow.word 3 2 16 15 14 13 10)]),
  ([(9,12),(1,12),(12,15),(10,14)],[.inr ((9,12),(1,12),C8AdaptiveRow.word 3 2 1 12 9 8 7),.inr ((9,12),(12,15),C8AdaptiveRow.word 0 16 15 12 9 8 7),.inr ((9,12),(10,14),C8AdaptiveRow.word 7 8 9 12 13 14 10),.inr ((1,12),(12,15),C8AdaptiveRow.word 0 16 15 12 1 2 3),.inl ((1,12),(10,14),C8RimCover.word 10 11 12 1 0 16 15 14),.inr ((12,15),(10,14),C8AdaptiveRow.word 0 16 15 12 13 14 10)]),
  ([(0,13),(1,15),(9,15)],[.inr ((0,13),(1,15),C8AdaptiveRow.word 0 13 14 15 1 2 3),.inl ((0,13),(9,15),C8RimCover.word 9 10 11 12 13 0 16 15),.inr ((1,15),(9,15),C8AdaptiveRow.word 3 2 1 15 9 8 7)]),
]⟩
private theorem check28 : C8AdaptiveRimCover.Checked p28 cover28 43 := by
  constructor <;> decide +kernel

private def p29 : List (Fin 17) := [0,3,5,7,12]
private def cover29 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨0,7,(0,2),0,false,true⟩,⟨3,12,(0,3),0,false,false⟩,⟨5,12,(0,5),0,false,false⟩,⟨0,3,(0,8),0,false,false⟩,⟨3,7,(0,9),3,true,false⟩,⟨5,12,(0,12),5,true,false⟩,⟨3,12,(0,14),3,true,false⟩,⟨0,7,(1,3),1,false,true⟩,⟨3,7,(1,4),2,true,true⟩,⟨5,7,(1,6),4,true,true⟩,⟨0,3,(1,7),1,false,false⟩,⟨3,12,(1,9),2,true,true⟩,⟨3,7,(1,10),2,true,false⟩,⟨5,12,(1,13),4,true,false⟩,⟨0,3,(1,14),3,true,true⟩,⟨3,12,(1,15),2,true,false⟩,⟨0,12,(1,16),1,false,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨0,3,(2,6),2,false,false⟩,⟨3,12,(2,8),1,true,true⟩,⟨5,12,(2,10),3,true,true⟩,⟨3,7,(2,11),1,true,false⟩,⟨0,3,(2,13),4,true,true⟩,⟨5,12,(2,14),3,true,false⟩,⟨0,12,(2,15),2,false,false⟩,⟨3,12,(2,16),1,true,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨3,12,(3,7),0,false,true⟩,⟨5,12,(3,9),2,true,true⟩,⟨7,12,(3,11),4,true,true⟩,⟨3,7,(3,12),0,false,false⟩,⟨0,12,(3,14),3,false,false⟩,⟨5,12,(3,15),2,true,false⟩,⟨0,7,(3,16),1,true,true⟩,⟨0,7,(4,6),4,false,true⟩,⟨5,12,(4,8),1,true,true⟩,⟨3,5,(4,9),1,false,false⟩,⟨7,12,(4,10),3,true,true⟩,⟨0,12,(4,13),4,false,false⟩,⟨0,7,(4,15),2,true,true⟩,⟨5,12,(4,16),1,true,false⟩,⟨5,12,(5,7),0,false,true⟩,⟨7,12,(5,9),2,true,true⟩,⟨3,7,(5,10),2,false,false⟩,⟨0,7,(5,14),3,true,true⟩,⟨7,12,(6,8),1,true,true⟩,⟨3,7,(6,9),3,false,false⟩,⟨3,12,(6,10),3,false,true⟩,⟨5,7,(6,11),1,false,false⟩,⟨3,12,(6,14),3,false,false⟩,⟨0,3,(6,15),2,true,false⟩,⟨5,12,(7,9),2,false,true⟩,⟨3,12,(7,11),4,false,true⟩,⟨0,7,(7,12),5,true,false⟩,⟨3,12,(7,13),4,false,false⟩,⟨5,12,(7,15),2,false,false⟩,⟨0,3,(7,16),1,true,false⟩,⟨5,12,(8,10),3,false,true⟩,⟨3,12,(8,12),5,false,false⟩,⟨0,7,(8,13),4,true,false⟩,⟨5,12,(8,14),3,false,false⟩,⟨7,12,(8,16),1,false,false⟩,⟨5,12,(9,11),4,false,true⟩,⟨5,12,(9,13),4,false,false⟩,⟨0,7,(9,14),3,true,false⟩,⟨7,12,(9,15),2,false,false⟩,⟨5,12,(10,12),5,false,false⟩,⟨7,12,(10,14),3,false,false⟩,⟨0,7,(10,15),2,true,false⟩,⟨7,12,(11,13),4,false,false⟩,⟨3,12,(11,16),4,true,true⟩,⟨3,12,(12,15),5,true,false⟩,⟨3,12,(13,16),4,true,false⟩],[
  ([(3,8),(1,12)],[.inl ((3,8),(1,12),C8RimCover.word 1 2 3 8 9 10 11 12)]),
  ([(0,15),(10,16)],[.inl ((0,15),(10,16),C8RimCover.word 10 11 12 13 14 15 0 16)]),
  ([(2,7),(0,11)],[.inl ((2,7),(0,11),C8RimCover.word 0 1 2 7 8 9 10 11)]),
  ([(2,5),(5,13)],[.inl ((2,5),(5,13),C8RimCover.word 13 14 15 16 0 1 2 5)]),
  ([(0,13)],[]),
  ([(12,14)],[]),
  ([(5,16)],[]),
  ([(4,12)],[]),
  ([(3,6)],[]),
  ([(5,11)],[]),
  ([(1,5)],[]),
  ([(14,16)],[]),
  ([(9,12)],[]),
  ([(13,15)],[]),
  ([(4,7)],[]),
  ([(6,12)],[]),
  ([(12,16)],[]),
  ([(8,11)],[]),
  ([(10,13)],[]),
  ([(5,8)],[]),
  ([(0,6)],[]),
  ([(0,4)],[]),
  ([(7,10)],[]),
  ([(11,15)],[]),
  ([(11,14)],[]),
]⟩
private theorem check29 : C8AdaptiveRimCover.Checked p29 cover29 43 := by
  constructor <;> decide +kernel

private def p30 : List (Fin 17) := [0,3,5,7,15]
private def cover30 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨5,15,(0,2),3,true,false⟩,⟨7,15,(0,4),3,true,false⟩,⟨3,7,(0,5),3,true,true⟩,⟨3,15,(0,6),3,false,false⟩,⟨5,15,(0,8),3,false,false⟩,⟨3,7,(0,9),3,true,false⟩,⟨0,7,(0,12),0,false,false⟩,⟨3,15,(0,13),3,true,true⟩,⟨5,15,(0,15),5,true,false⟩,⟨5,15,(1,3),2,true,false⟩,⟨3,7,(1,4),2,true,true⟩,⟨7,15,(1,5),2,true,false⟩,⟨5,7,(1,6),4,true,true⟩,⟨5,15,(1,7),2,false,false⟩,⟨7,15,(1,9),2,false,false⟩,⟨3,7,(1,10),2,true,false⟩,⟨3,15,(1,12),2,true,true⟩,⟨5,15,(1,14),4,true,true⟩,⟨5,15,(1,16),4,true,false⟩,⟨5,15,(2,4),1,true,false⟩,⟨7,15,(2,6),1,true,false⟩,⟨7,15,(2,8),1,false,false⟩,⟨0,7,(2,10),2,false,false⟩,⟨3,15,(2,11),1,true,true⟩,⟨5,15,(2,13),3,true,true⟩,⟨7,15,(2,15),5,true,false⟩,⟨5,15,(3,5),0,false,false⟩,⟨7,15,(3,7),0,false,false⟩,⟨0,7,(3,9),3,false,false⟩,⟨5,15,(3,12),2,true,true⟩,⟨7,15,(3,14),4,true,true⟩,⟨7,15,(3,16),4,true,false⟩,⟨0,7,(4,6),4,false,true⟩,⟨0,7,(4,8),4,false,false⟩,⟨3,5,(4,9),1,false,false⟩,⟨7,15,(4,13),3,true,true⟩,⟨0,7,(4,15),2,true,true⟩,⟨3,5,(4,16),4,true,true⟩,⟨0,7,(5,7),5,false,false⟩,⟨5,15,(5,10),0,false,true⟩,⟨0,7,(5,14),3,true,true⟩,⟨3,7,(6,9),3,false,false⟩,⟨7,15,(6,11),1,true,true⟩,⟨0,3,(6,15),2,true,false⟩,⟨7,15,(7,10),0,false,true⟩,⟨5,15,(7,12),2,false,true⟩,⟨3,7,(7,15),5,true,false⟩,⟨3,15,(7,16),4,false,false⟩,⟨7,15,(8,11),1,false,true⟩,⟨5,15,(8,13),3,false,true⟩,⟨3,7,(8,16),4,true,false⟩,⟨7,15,(9,12),2,false,true⟩,⟨5,15,(9,14),4,false,true⟩,⟨7,15,(10,13),3,false,true⟩,⟨5,15,(10,15),5,false,false⟩,⟨7,15,(11,14),4,false,true⟩,⟨7,15,(11,16),4,false,false⟩,⟨7,15,(12,15),5,false,false⟩,⟨3,15,(14,16),4,true,true⟩],[
  ([(4,7)],[]),
  ([(5,16)],[]),
  ([(5,8)],[]),
  ([(13,15),(8,14)],[.inl ((13,15),(8,14),C8RimCover.word 8 9 10 11 12 13 15 14)]),
  ([(6,10),(9,13)],[.inl ((6,10),(9,13),C8RimCover.word 6 7 8 9 13 12 11 10)]),
  ([(12,16)],[]),
  ([(3,6),(6,14)],[.inl ((3,6),(6,14),C8RimCover.word 14 15 16 0 1 2 3 6)]),
  ([(12,14),(7,13)],[.inl ((12,14),(7,13),C8RimCover.word 7 8 9 10 11 12 14 13)]),
  ([(5,9),(8,12)],[.inl ((5,9),(8,12),C8RimCover.word 5 6 7 8 12 11 10 9)]),
  ([(11,15)],[]),
  ([(11,13),(5,13)],[.inl ((11,13),(5,13),C8RimCover.word 5 6 7 8 9 10 11 13)]),
  ([(2,5),(3,15)],[.inl ((2,5),(3,15),C8RimCover.word 3 4 5 2 1 0 16 15)]),
  ([(2,16),(4,12)],[.inl ((2,16),(4,12),C8RimCover.word 2 3 4 12 13 14 15 16)]),
  ([(0,14),(3,11)],[.inl ((0,14),(3,11),C8RimCover.word 0 1 2 3 11 12 13 14)]),
  ([(6,8)],[]),
  ([(13,16)],[]),
  ([(1,15)],[]),
  ([(7,9)],[]),
  ([(8,10),(9,15)],[.inl ((8,10),(9,15),C8RimCover.word 8 9 15 14 13 12 11 10)]),
  ([(7,11),(10,14)],[.inl ((7,11),(10,14),C8RimCover.word 7 8 9 10 14 13 12 11)]),
  ([(10,12),(0,11)],[.inl ((10,12),(0,11),C8RimCover.word 10 11 0 16 15 14 13 12)]),
  ([(3,8),(10,16)],[.inl ((3,8),(10,16),C8RimCover.word 8 9 10 16 0 1 2 3)]),
  ([(2,7),(0,3)],[.inl ((2,7),(0,3),C8RimCover.word 0 1 2 7 6 5 4 3)]),
  ([(9,11),(4,10)],[.inl ((9,11),(4,10),C8RimCover.word 4 5 6 7 8 9 11 10)]),
  ([(6,12),(1,13)],[.inl ((6,12),(1,13),C8RimCover.word 1 2 3 4 5 6 12 13)]),
  ([(2,14),(5,11)],[.inl ((2,14),(5,11),C8RimCover.word 2 3 4 5 11 12 13 14)]),
]⟩
private theorem check30 : C8AdaptiveRimCover.Checked p30 cover30 43 := by
  constructor <;> decide +kernel

private def p31 : List (Fin 17) := [0,3,5,8,10]
private def cover31 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨0,8,(0,3),0,false,true⟩,⟨0,10,(0,5),0,false,true⟩,⟨3,8,(0,6),3,true,true⟩,⟨5,8,(0,8),5,true,false⟩,⟨3,10,(0,12),3,true,false⟩,⟨0,8,(0,13),0,false,false⟩,⟨0,10,(0,15),0,false,false⟩,⟨0,8,(1,4),1,false,true⟩,⟨3,8,(1,5),2,true,true⟩,⟨0,10,(1,6),1,false,true⟩,⟨5,8,(1,7),4,true,true⟩,⟨5,10,(1,9),4,true,true⟩,⟨0,8,(1,12),1,false,false⟩,⟨3,10,(1,13),2,true,false⟩,⟨0,10,(1,14),1,false,false⟩,⟨0,5,(1,16),1,true,true⟩,⟨3,8,(2,4),1,true,true⟩,⟨0,8,(2,5),2,false,true⟩,⟨5,8,(2,6),3,true,true⟩,⟨0,10,(2,7),2,false,true⟩,⟨5,10,(2,8),3,true,true⟩,⟨5,8,(2,10),3,true,false⟩,⟨0,8,(2,11),2,false,false⟩,⟨0,10,(2,13),2,false,false⟩,⟨3,10,(2,14),1,true,false⟩,⟨0,5,(2,15),2,true,true⟩,⟨3,10,(3,5),0,false,true⟩,⟨0,8,(3,6),3,false,true⟩,⟨5,10,(3,7),2,true,true⟩,⟨0,10,(3,8),3,false,true⟩,⟨5,8,(3,11),2,true,false⟩,⟨0,10,(3,12),3,false,false⟩,⟨0,5,(3,14),3,true,true⟩,⟨3,10,(3,15),0,false,false⟩,⟨5,10,(4,6),1,true,true⟩,⟨0,8,(4,7),4,false,true⟩,⟨8,10,(4,9),4,true,true⟩,⟨5,8,(4,12),1,true,false⟩,⟨0,5,(4,13),4,true,true⟩,⟨3,5,(4,16),4,true,true⟩,⟨3,10,(5,7),2,false,true⟩,⟨0,8,(5,8),5,false,false⟩,⟨0,10,(5,10),5,false,false⟩,⟨3,8,(5,11),2,false,false⟩,⟨5,8,(5,13),0,false,false⟩,⟨0,3,(5,14),3,true,false⟩,⟨3,10,(6,8),3,false,true⟩,⟨3,8,(6,10),3,false,false⟩,⟨5,8,(6,12),1,false,false⟩,⟨5,10,(6,14),1,false,false⟩,⟨0,3,(6,15),2,true,false⟩,⟨3,10,(7,9),4,false,true⟩,⟨5,8,(7,11),2,false,false⟩,⟨5,10,(7,13),2,false,false⟩,⟨0,10,(7,15),2,true,true⟩,⟨3,8,(7,16),4,true,true⟩,⟨3,10,(8,10),5,false,false⟩,⟨5,10,(8,12),3,false,false⟩,⟨0,10,(8,14),3,true,true⟩,⟨5,10,(9,11),4,false,false⟩,⟨0,10,(9,13),4,true,true⟩,⟨8,10,(9,14),1,false,false⟩,⟨0,10,(10,12),5,true,false⟩,⟨0,8,(10,14),3,true,false⟩,⟨3,10,(10,15),5,true,false⟩,⟨0,10,(11,13),4,true,false⟩,⟨0,8,(11,15),2,true,false⟩,⟨3,10,(11,16),4,true,false⟩,⟨0,10,(12,14),3,true,false⟩,⟨0,8,(12,16),1,true,false⟩,⟨0,10,(13,15),2,true,false⟩,⟨0,10,(14,16),1,true,false⟩],[
  ([(3,16)],[]),
  ([(1,15)],[]),
  ([(8,11)],[]),
  ([(5,9)],[]),
  ([(0,14)],[]),
  ([(3,9)],[]),
  ([(4,10)],[]),
  ([(4,8)],[]),
  ([(0,4)],[]),
  ([(10,16)],[]),
  ([(0,2)],[]),
  ([(9,15)],[]),
  ([(13,16)],[]),
  ([(9,12)],[]),
  ([(1,3)],[]),
  ([(10,13),(6,11)],[.inl ((10,13),(6,11),C8RimCover.word 6 7 8 9 10 13 12 11)]),
  ([(0,11)],[]),
  ([(0,9),(6,9)],[.inl ((0,9),(6,9),C8RimCover.word 0 1 2 3 4 5 6 9)]),
  ([(1,10),(7,10)],[.inl ((1,10),(7,10),C8RimCover.word 1 2 3 4 5 6 7 10)]),
  ([(12,15),(8,13)],[.inl ((12,15),(8,13),C8RimCover.word 8 9 10 11 12 15 14 13)]),
  ([(11,14),(7,12)],[.inl ((11,14),(7,12),C8RimCover.word 7 8 9 10 11 14 13 12)]),
  ([(5,16)],[]),
  ([(4,15)],[]),
  ([(8,16),(2,16)],[.inl ((8,16),(2,16),C8RimCover.word 2 3 4 5 6 7 8 16)]),
]⟩
private theorem check31 : C8AdaptiveRimCover.Checked p31 cover31 43 := by
  constructor <;> decide +kernel

private def p34 : List (Fin 17) := [0,3,5,8,15]
private def cover34 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨5,15,(0,2),3,true,false⟩,⟨0,8,(0,3),0,false,true⟩,⟨8,15,(0,5),3,true,false⟩,⟨3,15,(0,6),3,false,false⟩,⟨5,15,(0,8),3,false,false⟩,⟨8,15,(0,11),3,false,false⟩,⟨3,15,(0,13),3,true,true⟩,⟨5,15,(0,15),5,true,false⟩,⟨5,15,(1,3),2,true,false⟩,⟨0,8,(1,4),1,false,true⟩,⟨3,15,(1,5),2,false,false⟩,⟨8,15,(1,6),2,true,false⟩,⟨5,15,(1,7),2,false,false⟩,⟨5,8,(1,9),4,true,false⟩,⟨8,15,(1,10),2,false,false⟩,⟨3,15,(1,12),2,true,true⟩,⟨5,15,(1,14),4,true,true⟩,⟨5,15,(1,16),4,true,false⟩,⟨5,15,(2,4),1,true,false⟩,⟨0,8,(2,5),2,false,true⟩,⟨5,15,(2,6),1,false,false⟩,⟨8,15,(2,7),1,true,false⟩,⟨0,5,(2,8),2,false,false⟩,⟨5,8,(2,10),3,true,false⟩,⟨3,15,(2,11),1,true,true⟩,⟨5,15,(2,13),3,true,true⟩,⟨0,5,(2,15),2,true,true⟩,⟨5,15,(3,5),0,false,false⟩,⟨0,8,(3,6),3,false,true⟩,⟨0,5,(3,7),3,false,false⟩,⟨8,15,(3,8),0,false,false⟩,⟨5,8,(3,11),2,true,false⟩,⟨5,15,(3,12),2,true,true⟩,⟨0,5,(3,14),3,true,true⟩,⟨8,15,(3,15),5,true,false⟩,⟨0,5,(4,6),4,false,false⟩,⟨0,8,(4,7),4,false,true⟩,⟨3,5,(4,9),1,false,false⟩,⟨5,8,(4,12),1,true,false⟩,⟨0,5,(4,13),4,true,true⟩,⟨8,15,(4,16),4,true,false⟩,⟨0,8,(5,8),5,false,false⟩,⟨5,15,(5,10),0,false,true⟩,⟨3,8,(5,11),2,false,false⟩,⟨8,15,(5,13),3,true,true⟩,⟨0,3,(5,14),3,true,false⟩,⟨3,8,(6,10),3,false,false⟩,⟨5,15,(6,11),1,false,true⟩,⟨8,15,(6,12),2,true,true⟩,⟨0,8,(6,14),3,true,true⟩,⟨0,3,(6,15),2,true,false⟩,⟨3,8,(7,9),4,false,false⟩,⟨8,15,(7,11),1,true,true⟩,⟨5,15,(7,12),2,false,true⟩,⟨0,8,(7,13),4,true,true⟩,⟨3,15,(7,16),4,false,false⟩,⟨8,15,(8,10),0,false,true⟩,⟨0,8,(8,12),5,true,false⟩,⟨5,15,(8,13),3,false,true⟩,⟨8,15,(9,11),1,false,true⟩,⟨0,8,(9,13),4,true,false⟩,⟨5,15,(9,14),4,false,true⟩,⟨8,15,(10,12),2,false,true⟩,⟨0,8,(10,14),3,true,false⟩,⟨5,15,(10,15),5,false,false⟩,⟨8,15,(11,13),3,false,true⟩,⟨0,8,(11,15),2,true,false⟩,⟨0,15,(11,16),1,true,true⟩,⟨8,15,(12,14),4,false,true⟩,⟨8,15,(12,16),4,false,false⟩,⟨8,15,(13,15),5,false,false⟩,⟨3,15,(14,16),4,true,true⟩],[
  ([(3,16)],[]),
  ([(10,16)],[]),
  ([(9,12)],[]),
  ([(5,16)],[]),
  ([(0,4)],[]),
  ([(9,15)],[]),
  ([(5,9)],[]),
  ([(8,11)],[]),
  ([(0,14)],[]),
  ([(7,10)],[]),
  ([(6,8)],[]),
  ([(4,15)],[]),
  ([(4,8)],[]),
  ([(5,7)],[]),
  ([(13,16)],[]),
  ([(0,9),(6,9)],[.inl ((0,9),(6,9),C8RimCover.word 0 1 2 3 4 5 6 9)]),
  ([(11,14),(1,13)],[.inl ((11,14),(1,13),C8RimCover.word 11 12 13 1 0 16 15 14)]),
  ([(12,15),(2,14)],[.inl ((12,15),(2,14),C8RimCover.word 12 13 14 2 1 0 16 15)]),
  ([(8,14)],[]),
  ([(3,9),(0,12)],[.inl ((3,9),(0,12),C8RimCover.word 0 1 2 3 9 10 11 12)]),
  ([(4,10)],[]),
  ([(10,13)],[]),
  ([(8,16),(2,16)],[.inl ((8,16),(2,16),C8RimCover.word 2 3 4 5 6 7 8 16)]),
  ([(7,15),(1,15)],[.inl ((7,15),(1,15),C8RimCover.word 1 2 3 4 5 6 7 15)]),
]⟩
private theorem check34 : C8AdaptiveRimCover.Checked p34 cover34 43 := by
  constructor <;> decide +kernel

private def p35 : List (Fin 17) := [0,3,5,10,12]
private def cover35 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨3,12,(0,3),0,false,false⟩,⟨5,12,(0,5),0,false,false⟩,⟨3,10,(0,8),3,true,true⟩,⟨5,12,(0,12),5,true,false⟩,⟨3,12,(0,14),3,true,false⟩,⟨0,10,(0,15),0,false,false⟩,⟨0,10,(1,6),1,false,true⟩,⟨3,10,(1,7),2,true,true⟩,⟨5,10,(1,9),4,true,true⟩,⟨5,12,(1,13),4,true,false⟩,⟨0,10,(1,14),1,false,false⟩,⟨3,12,(1,15),2,true,false⟩,⟨0,12,(1,16),1,false,false⟩,⟨3,10,(2,6),1,true,true⟩,⟨0,10,(2,7),2,false,true⟩,⟨5,10,(2,8),3,true,true⟩,⟨5,12,(2,10),3,true,true⟩,⟨0,10,(2,13),2,false,false⟩,⟨5,12,(2,14),3,true,false⟩,⟨0,12,(2,15),2,false,false⟩,⟨3,12,(2,16),1,true,false⟩,⟨3,10,(3,5),0,false,true⟩,⟨5,10,(3,7),2,true,true⟩,⟨0,10,(3,8),3,false,true⟩,⟨5,12,(3,9),2,true,true⟩,⟨0,10,(3,12),3,false,false⟩,⟨0,12,(3,14),3,false,false⟩,⟨5,12,(3,15),2,true,false⟩,⟨5,10,(4,6),1,true,true⟩,⟨5,12,(4,8),1,true,true⟩,⟨3,5,(4,9),1,false,false⟩,⟨0,12,(4,13),4,false,false⟩,⟨5,12,(4,16),1,true,false⟩,⟨5,12,(5,7),0,false,true⟩,⟨3,12,(5,9),2,false,true⟩,⟨0,10,(5,10),5,false,false⟩,⟨3,10,(5,13),2,false,false⟩,⟨0,3,(5,14),3,true,false⟩,⟨5,12,(6,8),1,false,true⟩,⟨3,12,(6,10),3,false,true⟩,⟨10,12,(6,11),4,true,true⟩,⟨3,10,(6,12),3,false,false⟩,⟨5,10,(6,14),1,false,false⟩,⟨0,3,(6,15),2,true,false⟩,⟨5,12,(7,9),2,false,true⟩,⟨3,12,(7,11),4,false,true⟩,⟨5,10,(7,13),2,false,false⟩,⟨5,12,(7,15),2,false,false⟩,⟨0,3,(7,16),1,true,false⟩,⟨5,12,(8,10),3,false,true⟩,⟨5,10,(8,12),3,false,false⟩,⟨5,12,(8,14),3,false,false⟩,⟨0,12,(8,16),1,true,true⟩,⟨5,12,(9,11),4,false,true⟩,⟨5,12,(9,13),4,false,false⟩,⟨0,12,(9,15),2,true,true⟩,⟨5,12,(10,12),5,false,false⟩,⟨0,12,(10,14),3,true,true⟩,⟨3,10,(10,15),5,true,false⟩,⟨0,12,(11,13),4,true,true⟩,⟨10,12,(11,16),1,false,false⟩,⟨0,10,(12,14),3,true,false⟩,⟨3,12,(12,15),5,true,false⟩,⟨0,10,(13,15),2,true,false⟩,⟨3,12,(13,16),4,true,false⟩,⟨0,10,(14,16),1,true,false⟩],[
  ([(10,13)],[]),
  ([(4,10)],[]),
  ([(10,16)],[]),
  ([(1,5)],[]),
  ([(0,4)],[]),
  ([(5,11)],[]),
  ([(11,15)],[]),
  ([(1,3)],[]),
  ([(2,4)],[]),
  ([(9,12)],[]),
  ([(0,11)],[]),
  ([(12,16)],[]),
  ([(3,11),(11,14)],[.inl ((3,11),(11,14),C8RimCover.word 14 15 16 0 1 2 3 11)]),
  ([(4,12),(1,4)],[.inl ((4,12),(1,4),C8RimCover.word 12 13 14 15 16 0 1 4)]),
  ([(8,11),(2,11)],[.inl ((8,11),(2,11),C8RimCover.word 2 3 4 5 6 7 8 11)]),
  ([(0,2),(1,12)],[.inl ((0,2),(1,12),C8RimCover.word 1 2 0 16 15 14 13 12)]),
  ([(3,16),(0,13)],[.inl ((3,16),(0,13),C8RimCover.word 0 1 2 3 16 15 14 13)]),
  ([(4,7),(0,9)],[.inl ((4,7),(0,9),C8RimCover.word 0 1 2 3 4 7 8 9)]),
  ([(2,5),(1,10)],[.inl ((2,5),(1,10),C8RimCover.word 1 2 5 6 7 8 9 10)]),
  ([(3,6)],[]),
  ([(7,10),(9,14)],[.inl ((7,10),(9,14),C8RimCover.word 7 8 9 14 13 12 11 10)]),
  ([(5,8),(7,12)],[.inl ((5,8),(7,12),C8RimCover.word 5 6 7 12 11 10 9 8)]),
  ([(4,15),(8,13)],[.inl ((4,15),(8,13),C8RimCover.word 4 5 6 7 8 13 14 15)]),
  ([(5,16)],[]),
  ([(6,9)],[]),
  ([(0,6)],[]),
]⟩
private theorem check35 : C8AdaptiveRimCover.Checked p35 cover35 43 := by
  constructor <;> decide +kernel

private def p37 : List (Fin 17) := [0,3,5,10,15]
private def cover37 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨5,15,(0,2),3,true,false⟩,⟨0,10,(0,5),0,false,true⟩,⟨3,15,(0,6),3,false,false⟩,⟨5,15,(0,8),3,false,false⟩,⟨3,10,(0,12),3,true,false⟩,⟨10,15,(0,13),3,false,false⟩,⟨5,15,(0,15),5,true,false⟩,⟨5,15,(1,3),2,true,false⟩,⟨3,15,(1,5),2,false,false⟩,⟨0,10,(1,6),1,false,true⟩,⟨5,15,(1,7),2,false,false⟩,⟨5,10,(1,9),4,true,true⟩,⟨10,15,(1,12),2,false,false⟩,⟨3,10,(1,13),2,true,false⟩,⟨5,15,(1,14),4,true,true⟩,⟨5,15,(1,16),4,true,false⟩,⟨5,15,(2,4),1,true,false⟩,⟨5,15,(2,6),1,false,false⟩,⟨0,10,(2,7),2,false,true⟩,⟨5,10,(2,8),3,true,true⟩,⟨10,15,(2,11),1,false,false⟩,⟨5,15,(2,13),3,true,true⟩,⟨3,10,(2,14),1,true,false⟩,⟨0,5,(2,15),2,true,true⟩,⟨5,15,(3,5),0,false,false⟩,⟨5,10,(3,7),2,true,true⟩,⟨0,10,(3,8),3,false,true⟩,⟨5,15,(3,12),2,true,true⟩,⟨0,5,(3,14),3,true,true⟩,⟨3,10,(3,15),0,false,false⟩,⟨5,10,(4,6),1,true,true⟩,⟨3,5,(4,9),1,false,false⟩,⟨0,5,(4,13),4,true,true⟩,⟨3,5,(4,16),4,true,true⟩,⟨3,10,(5,7),2,false,true⟩,⟨5,15,(5,10),0,false,true⟩,⟨3,10,(5,13),2,false,false⟩,⟨0,3,(5,14),3,true,false⟩,⟨3,10,(6,8),3,false,true⟩,⟨5,15,(6,11),1,false,true⟩,⟨3,10,(6,12),3,false,false⟩,⟨10,15,(6,14),4,true,true⟩,⟨0,3,(6,15),2,true,false⟩,⟨3,10,(7,9),4,false,true⟩,⟨3,10,(7,11),4,false,false⟩,⟨5,15,(7,12),2,false,true⟩,⟨10,15,(7,13),3,true,true⟩,⟨0,10,(7,15),2,true,true⟩,⟨3,15,(7,16),4,false,false⟩,⟨3,10,(8,10),5,false,false⟩,⟨10,15,(8,12),2,true,true⟩,⟨5,15,(8,13),3,false,true⟩,⟨0,10,(8,14),3,true,true⟩,⟨10,15,(9,11),1,true,true⟩,⟨0,10,(9,13),4,true,true⟩,⟨5,15,(9,14),4,false,true⟩,⟨0,10,(10,12),5,true,false⟩,⟨5,15,(10,15),5,false,false⟩,⟨0,10,(11,13),4,true,false⟩,⟨3,10,(11,16),4,true,false⟩,⟨0,10,(12,14),3,true,false⟩,⟨0,10,(13,15),2,true,false⟩,⟨10,15,(14,16),4,false,false⟩],[
  ([(4,10),(12,16),(10,14)],[.inr ((4,10),(12,16),C8AdaptiveRow.word 0 16 12 11 10 4 3),.inr ((4,10),(10,14),C8AdaptiveRow.word 0 16 15 14 10 4 3),.inr ((12,16),(10,14),C8AdaptiveRow.word 0 16 12 11 10 14 15)]),
  ([(10,16),(4,12),(5,9)],[.inr ((10,16),(4,12),C8AdaptiveRow.word 0 16 10 11 12 4 3),.inr ((10,16),(5,9),C8AdaptiveRow.word 0 16 10 9 5 4 3),.inr ((4,12),(5,9),C8AdaptiveRow.word 3 4 12 11 10 9 5)]),
  ([(1,15),(3,11),(5,16),(8,16)],[.inl ((1,15),(3,11),C8RimCover.word 1 2 3 11 12 13 14 15),.inr ((1,15),(5,16),C8AdaptiveRow.word 0 1 15 16 5 4 3),.inr ((1,15),(8,16),C8AdaptiveRow.word 0 1 15 16 8 9 10),.inr ((3,11),(5,16),C8AdaptiveRow.word 0 16 5 4 3 11 10),.inr ((3,11),(8,16),C8AdaptiveRow.word 0 16 8 9 10 11 3),.inr ((5,16),(8,16),C8AdaptiveRow.word 3 4 5 16 8 9 10)]),
  ([(0,14),(2,10),(0,3),(11,14)],[.inl ((0,14),(2,10),C8RimCover.word 0 1 2 10 11 12 13 14),.inr ((0,14),(0,3),C8AdaptiveRow.word 3 0 14 13 12 11 10),.inr ((0,14),(11,14),C8AdaptiveRow.word 3 2 1 0 14 11 10),.inr ((2,10),(0,3),C8AdaptiveRow.word 5 4 3 0 1 2 10),.inl ((2,10),(11,14),C8RimCover.word 10 11 14 15 16 0 1 2),.inr ((0,3),(11,14),C8AdaptiveRow.word 3 0 16 15 14 11 10)]),
  ([(3,6),(4,8),(6,9),(1,10)],[.inr ((3,6),(4,8),C8AdaptiveRow.word 3 6 5 4 8 9 10),.inr ((3,6),(6,9),C8AdaptiveRow.word 0 1 2 3 6 9 10),.inl ((3,6),(1,10),C8RimCover.word 1 2 3 6 7 8 9 10),.inr ((4,8),(6,9),C8AdaptiveRow.word 3 4 8 7 6 9 10),.inr ((4,8),(1,10),C8AdaptiveRow.word 0 1 10 9 8 4 3),.inl ((6,9),(1,10),C8RimCover.word 1 2 3 4 5 6 9 10)]),
  ([(2,5),(0,9),(7,10)],[.inl ((2,5),(0,9),C8RimCover.word 0 1 2 5 6 7 8 9),.inr ((2,5),(7,10),C8AdaptiveRow.word 0 1 2 5 6 7 10),.inr ((0,9),(7,10),C8AdaptiveRow.word 10 7 8 9 0 16 15)]),
  ([(12,15),(0,11),(8,11)],[.inr ((12,15),(0,11),C8AdaptiveRow.word 3 2 1 0 11 12 15),.inr ((12,15),(8,11),C8AdaptiveRow.word 5 6 7 8 11 12 15),.inr ((0,11),(8,11),C8AdaptiveRow.word 10 9 8 11 0 16 15)]),
  ([(9,12),(3,9),(5,8)],[.inr ((9,12),(3,9),C8AdaptiveRow.word 5 4 3 9 12 11 10),.inr ((9,12),(5,8),C8AdaptiveRow.word 5 8 9 12 13 14 15),.inr ((3,9),(5,8),C8AdaptiveRow.word 0 1 2 3 9 8 5)]),
  ([(10,13),(11,15),(13,16),(2,16)],[.inr ((10,13),(11,15),C8AdaptiveRow.word 0 16 15 11 12 13 10),.inr ((10,13),(13,16),C8AdaptiveRow.word 3 2 1 0 16 13 10),.inr ((10,13),(2,16),C8AdaptiveRow.word 3 2 16 15 14 13 10),.inr ((11,15),(13,16),C8AdaptiveRow.word 0 16 13 14 15 11 10),.inr ((11,15),(2,16),C8AdaptiveRow.word 0 1 2 16 15 11 10),.inr ((13,16),(2,16),C8AdaptiveRow.word 0 1 2 16 13 14 15)]),
  ([(9,15),(5,11),(0,4)],[.inr ((9,15),(5,11),C8AdaptiveRow.word 0 16 15 9 10 11 5),.inr ((9,15),(0,4),C8AdaptiveRow.word 3 4 0 16 15 9 10),.inr ((5,11),(0,4),C8AdaptiveRow.word 10 11 5 4 0 16 15)]),
  ([(3,16),(1,4),(4,7)],[.inr ((3,16),(1,4),C8AdaptiveRow.word 0 16 3 2 1 4 5),.inr ((3,16),(4,7),C8AdaptiveRow.word 0 16 3 4 7 6 5),.inr ((1,4),(4,7),C8AdaptiveRow.word 0 1 4 7 8 9 10)]),
  ([(6,10),(4,15)],[.inr ((6,10),(4,15),C8AdaptiveRow.word 0 16 15 4 5 6 10)]),
]⟩
private theorem check37 : C8AdaptiveRimCover.Checked p37 cover37 43 := by
  constructor <;> decide +kernel

private def p38 : List (Fin 17) := [0,3,5,12,15]
private def cover38 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨5,15,(0,2),3,true,false⟩,⟨3,12,(0,3),0,false,false⟩,⟨5,12,(0,5),0,false,false⟩,⟨3,15,(0,6),3,false,false⟩,⟨5,15,(0,8),3,false,false⟩,⟨12,15,(0,9),3,true,false⟩,⟨5,12,(0,12),5,true,false⟩,⟨3,15,(0,13),3,true,true⟩,⟨3,12,(0,14),3,true,false⟩,⟨5,15,(0,15),5,true,false⟩,⟨5,15,(1,3),2,true,false⟩,⟨3,15,(1,5),2,false,false⟩,⟨5,15,(1,7),2,false,false⟩,⟨3,12,(1,9),2,true,true⟩,⟨12,15,(1,10),2,true,false⟩,⟨3,15,(1,12),2,true,true⟩,⟨5,12,(1,13),4,true,false⟩,⟨12,15,(1,14),2,false,false⟩,⟨3,12,(1,15),2,true,false⟩,⟨5,15,(1,16),4,true,false⟩,⟨5,15,(2,4),1,true,false⟩,⟨5,15,(2,6),1,false,false⟩,⟨3,12,(2,8),1,true,true⟩,⟨5,12,(2,10),3,true,true⟩,⟨12,15,(2,11),1,true,false⟩,⟨12,15,(2,13),1,false,false⟩,⟨5,12,(2,14),3,true,false⟩,⟨0,12,(2,15),2,false,false⟩,⟨3,12,(2,16),1,true,false⟩,⟨5,15,(3,5),0,false,false⟩,⟨3,12,(3,7),0,false,true⟩,⟨5,12,(3,9),2,true,true⟩,⟨12,15,(3,12),0,false,false⟩,⟨0,12,(3,14),3,false,false⟩,⟨5,12,(3,15),2,true,false⟩,⟨0,5,(4,6),4,false,false⟩,⟨5,12,(4,8),1,true,true⟩,⟨3,5,(4,9),1,false,false⟩,⟨0,12,(4,13),4,false,false⟩,⟨5,12,(4,16),1,true,false⟩,⟨5,12,(5,7),0,false,true⟩,⟨3,12,(5,9),2,false,true⟩,⟨5,15,(5,10),0,false,true⟩,⟨0,3,(5,14),3,true,false⟩,⟨5,12,(6,8),1,false,true⟩,⟨3,12,(6,10),3,false,true⟩,⟨5,15,(6,11),1,false,true⟩,⟨3,12,(6,14),3,false,false⟩,⟨0,3,(6,15),2,true,false⟩,⟨5,12,(7,9),2,false,true⟩,⟨3,12,(7,11),4,false,true⟩,⟨5,15,(7,12),2,false,true⟩,⟨3,12,(7,13),4,false,false⟩,⟨12,15,(7,15),5,true,false⟩,⟨3,15,(7,16),4,false,false⟩,⟨5,12,(8,10),3,false,true⟩,⟨3,12,(8,12),5,false,false⟩,⟨5,15,(8,13),3,false,true⟩,⟨12,15,(8,14),4,true,true⟩,⟨12,15,(8,16),4,true,false⟩,⟨5,12,(9,11),4,false,true⟩,⟨12,15,(9,13),3,true,true⟩,⟨5,15,(9,14),4,false,true⟩,⟨0,12,(9,15),2,true,true⟩,⟨5,12,(10,12),5,false,false⟩,⟨0,12,(10,14),3,true,true⟩,⟨5,15,(10,15),5,false,false⟩,⟨0,12,(11,13),4,true,true⟩,⟨3,12,(11,16),4,true,true⟩,⟨3,12,(12,15),5,true,false⟩,⟨3,12,(13,16),4,true,false⟩,⟨3,15,(14,16),4,true,true⟩],[
  ([(1,6),(6,12)],[.inl ((1,6),(6,12),C8RimCover.word 12 13 14 15 16 0 1 6)]),
  ([(3,8),(0,11)],[.inl ((3,8),(0,11),C8RimCover.word 0 1 2 3 8 9 10 11)]),
  ([(2,7),(10,16)],[.inl ((2,7),(10,16),C8RimCover.word 7 8 9 10 16 0 1 2)]),
  ([(5,13),(2,5)],[.inl ((5,13),(2,5),C8RimCover.word 13 14 15 16 0 1 2 5)]),
  ([(1,4),(4,12)],[.inl ((1,4),(4,12),C8RimCover.word 12 13 14 15 16 0 1 4)]),
  ([(11,14),(3,11)],[.inl ((11,14),(3,11),C8RimCover.word 14 15 16 0 1 2 3 11)]),
  ([(12,14)],[]),
  ([(10,13)],[]),
  ([(4,10)],[]),
  ([(13,15)],[]),
  ([(0,4)],[]),
  ([(12,16)],[]),
  ([(4,15)],[]),
  ([(3,6)],[]),
  ([(5,16)],[]),
  ([(6,9)],[]),
  ([(4,7)],[]),
  ([(9,12)],[]),
  ([(3,16)],[]),
  ([(5,8)],[]),
  ([(8,11)],[]),
  ([(11,15)],[]),
  ([(7,10)],[]),
  ([(5,11)],[]),
]⟩
private theorem check38 : C8AdaptiveRimCover.Checked p38 cover38 43 := by
  constructor <;> decide +kernel

private def p39 : List (Fin 17) := [0,3,5,13,15]
private def cover39 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨5,15,(0,2),3,true,false⟩,⟨5,13,(0,4),1,true,false⟩,⟨5,13,(0,6),1,false,false⟩,⟨5,15,(0,8),3,false,false⟩,⟨3,13,(0,11),3,true,true⟩,⟨5,13,(0,13),5,true,false⟩,⟨5,15,(0,15),5,true,false⟩,⟨5,15,(1,3),2,true,false⟩,⟨5,13,(1,5),0,false,false⟩,⟨5,15,(1,7),2,false,false⟩,⟨0,13,(1,9),1,false,true⟩,⟨3,13,(1,10),2,true,true⟩,⟨5,13,(1,12),4,true,true⟩,⟨5,15,(1,14),4,true,true⟩,⟨5,15,(1,16),4,true,false⟩,⟨5,15,(2,4),1,true,false⟩,⟨5,15,(2,6),1,false,false⟩,⟨0,5,(2,8),2,false,false⟩,⟨0,13,(2,10),2,false,true⟩,⟨5,13,(2,11),3,true,true⟩,⟨5,15,(2,13),3,true,true⟩,⟨13,15,(2,14),1,false,false⟩,⟨5,13,(2,15),3,true,false⟩,⟨0,13,(2,16),2,false,false⟩,⟨5,15,(3,5),0,false,false⟩,⟨0,5,(3,7),3,false,false⟩,⟨3,13,(3,8),0,false,true⟩,⟨0,13,(3,11),3,false,true⟩,⟨5,15,(3,12),2,true,true⟩,⟨0,5,(3,14),3,true,true⟩,⟨0,13,(3,15),3,false,false⟩,⟨5,13,(3,16),2,true,false⟩,⟨0,5,(4,6),4,false,false⟩,⟨5,13,(4,9),1,true,true⟩,⟨0,13,(4,12),4,false,true⟩,⟨0,5,(4,13),4,true,true⟩,⟨3,5,(4,16),4,true,true⟩,⟨5,13,(5,8),0,false,true⟩,⟨5,15,(5,10),0,false,true⟩,⟨0,13,(5,13),5,false,false⟩,⟨0,3,(5,14),3,true,false⟩,⟨3,13,(5,16),2,false,false⟩,⟨5,13,(6,9),1,false,true⟩,⟨5,15,(6,11),1,false,true⟩,⟨3,13,(6,15),3,false,false⟩,⟨5,13,(7,10),2,false,true⟩,⟨5,15,(7,12),2,false,true⟩,⟨5,13,(7,16),2,false,false⟩,⟨5,13,(8,11),3,false,true⟩,⟨5,15,(8,13),3,false,true⟩,⟨5,13,(9,12),4,false,true⟩,⟨13,15,(9,14),4,true,true⟩,⟨5,13,(10,13),5,false,false⟩,⟨5,15,(10,15),5,false,false⟩,⟨0,13,(11,14),3,true,true⟩,⟨0,15,(11,16),1,true,true⟩,⟨3,13,(12,16),4,true,true⟩,⟨3,13,(13,15),5,true,false⟩,⟨3,15,(14,16),4,true,true⟩],[
  ([(12,15)],[]),
  ([(4,15)],[]),
  ([(13,16)],[]),
  ([(5,7),(6,12)],[.inl ((5,7),(6,12),C8RimCover.word 5 6 12 11 10 9 8 7)]),
  ([(0,14),(6,14)],[.inl ((0,14),(6,14),C8RimCover.word 0 1 2 3 4 5 6 14)]),
  ([(6,8),(7,13)],[.inl ((6,8),(7,13),C8RimCover.word 6 7 13 12 11 10 9 8)]),
  ([(11,15),(8,12)],[.inl ((11,15),(8,12),C8RimCover.word 8 9 10 11 15 14 13 12)]),
  ([(5,9)],[]),
  ([(10,14),(7,11)],[.inl ((10,14),(7,11),C8RimCover.word 7 8 9 10 14 13 12 11)]),
  ([(4,8)],[]),
  ([(9,13),(6,10)],[.inl ((9,13),(6,10),C8RimCover.word 6 7 8 9 13 12 11 10)]),
  ([(7,9),(7,15)],[.inl ((7,9),(7,15),C8RimCover.word 9 10 11 12 13 14 15 7)]),
  ([(1,15),(0,5)],[.inl ((1,15),(0,5),C8RimCover.word 1 2 3 4 5 0 16 15)]),
  ([(4,7),(8,16)],[.inl ((4,7),(8,16),C8RimCover.word 7 8 16 0 1 2 3 4)]),
  ([(12,14),(0,9)],[.inl ((12,14),(0,9),C8RimCover.word 9 10 11 12 14 15 16 0)]),
  ([(2,5)],[]),
  ([(3,6)],[]),
  ([(11,13)],[]),
  ([(1,4)],[]),
  ([(10,12),(5,11)],[.inl ((10,12),(5,11),C8RimCover.word 5 6 7 8 9 10 12 11)]),
  ([(0,12),(3,9)],[.inl ((0,12),(3,9),C8RimCover.word 0 1 2 3 9 10 11 12)]),
  ([(8,10),(9,15)],[.inl ((8,10),(9,15),C8RimCover.word 8 9 15 14 13 12 11 10)]),
  ([(1,13),(0,3)],[.inl ((1,13),(0,3),C8RimCover.word 1 2 3 0 16 15 14 13)]),
  ([(4,10),(9,11)],[.inl ((4,10),(9,11),C8RimCover.word 4 5 6 7 8 9 11 10)]),
  ([(1,6),(10,16)],[.inl ((1,6),(10,16),C8RimCover.word 6 7 8 9 10 16 0 1)]),
  ([(8,14),(2,7)],[.inl ((8,14),(2,7),C8RimCover.word 7 8 14 15 16 0 1 2)]),
]⟩
private theorem check39 : C8AdaptiveRimCover.Checked p39 cover39 43 := by
  constructor <;> decide +kernel

private def p45 : List (Fin 17) := [0,3,8,10,15]
private def cover45 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨0,8,(0,3),0,false,true⟩,⟨8,15,(0,5),3,true,false⟩,⟨3,15,(0,6),3,false,false⟩,⟨3,10,(0,8),3,true,true⟩,⟨8,15,(0,11),3,false,false⟩,⟨3,10,(0,12),3,true,false⟩,⟨10,15,(0,13),3,false,false⟩,⟨0,10,(0,15),0,false,false⟩,⟨0,8,(1,4),1,false,true⟩,⟨3,15,(1,5),2,false,false⟩,⟨8,15,(1,6),2,true,false⟩,⟨3,10,(1,7),2,true,true⟩,⟨8,15,(1,10),2,false,false⟩,⟨10,15,(1,12),2,false,false⟩,⟨3,10,(1,13),2,true,false⟩,⟨0,10,(1,14),1,false,false⟩,⟨3,15,(2,4),1,false,false⟩,⟨0,8,(2,5),2,false,true⟩,⟨3,10,(2,6),1,true,true⟩,⟨8,15,(2,7),1,true,false⟩,⟨10,15,(2,11),1,false,false⟩,⟨0,10,(2,13),2,false,false⟩,⟨3,10,(2,14),1,true,false⟩,⟨3,10,(3,5),0,false,true⟩,⟨0,8,(3,6),3,false,true⟩,⟨8,15,(3,8),0,false,false⟩,⟨0,10,(3,12),3,false,false⟩,⟨8,15,(3,15),5,true,false⟩,⟨3,10,(4,6),1,false,true⟩,⟨0,8,(4,7),4,false,true⟩,⟨8,10,(4,9),4,true,true⟩,⟨3,8,(4,12),1,false,false⟩,⟨0,3,(4,13),4,true,false⟩,⟨8,15,(4,16),4,true,false⟩,⟨3,10,(5,7),2,false,true⟩,⟨0,8,(5,8),5,false,false⟩,⟨0,10,(5,10),5,false,false⟩,⟨3,8,(5,11),2,false,false⟩,⟨8,15,(5,13),3,true,true⟩,⟨0,3,(5,14),3,true,false⟩,⟨3,10,(6,8),3,false,true⟩,⟨3,8,(6,10),3,false,false⟩,⟨8,15,(6,12),2,true,true⟩,⟨10,15,(6,14),4,true,true⟩,⟨0,3,(6,15),2,true,false⟩,⟨3,10,(7,9),4,false,true⟩,⟨8,15,(7,11),1,true,true⟩,⟨10,15,(7,13),3,true,true⟩,⟨0,10,(7,15),2,true,true⟩,⟨3,15,(7,16),4,false,false⟩,⟨8,15,(8,10),0,false,true⟩,⟨10,15,(8,12),2,true,true⟩,⟨0,10,(8,14),3,true,true⟩,⟨10,15,(9,11),1,true,true⟩,⟨0,10,(9,13),4,true,true⟩,⟨8,10,(9,14),1,false,false⟩,⟨8,15,(10,12),2,false,true⟩,⟨0,8,(10,14),3,true,false⟩,⟨3,10,(10,15),5,true,false⟩,⟨8,15,(11,13),3,false,true⟩,⟨0,8,(11,15),2,true,false⟩,⟨3,10,(11,16),4,true,false⟩,⟨8,15,(12,14),4,false,true⟩,⟨8,15,(12,16),4,false,false⟩,⟨8,15,(13,15),5,false,false⟩,⟨10,15,(14,16),4,false,false⟩],[
  ([(1,9),(8,13),(12,15)],[.inl ((1,9),(8,13),C8RimCover.word 8 9 1 0 16 15 14 13),.inl ((1,9),(12,15),C8RimCover.word 9 10 11 12 15 16 0 1),.inl ((8,13),(12,15),C8RimCover.word 8 9 10 11 12 15 14 13)]),
  ([(2,10),(11,14)],[.inl ((2,10),(11,14),C8RimCover.word 10 11 14 15 16 0 1 2)]),
  ([(6,11),(10,13)],[.inl ((6,11),(10,13),C8RimCover.word 6 7 8 9 10 13 12 11)]),
  ([(3,11),(0,14)],[.inl ((3,11),(0,14),C8RimCover.word 0 1 2 3 11 12 13 14)]),
  ([(5,16),(2,8)],[.inl ((5,16),(2,8),C8RimCover.word 5 6 7 8 2 1 0 16)]),
  ([(7,12),(4,15)],[.inl ((7,12),(4,15),C8RimCover.word 4 5 6 7 12 13 14 15)]),
  ([(6,9),(0,9)],[.inl ((6,9),(0,9),C8RimCover.word 0 1 2 3 4 5 6 9)]),
  ([(2,16),(8,16)],[.inl ((2,16),(8,16),C8RimCover.word 2 3 4 5 6 7 8 16)]),
  ([(3,7),(0,4)],[.inl ((3,7),(0,4),C8RimCover.word 0 1 2 3 7 6 5 4)]),
  ([(5,9)],[]),
  ([(10,16)],[]),
  ([(3,14)],[]),
  ([(0,2)],[]),
  ([(7,10)],[]),
  ([(3,16)],[]),
  ([(3,9)],[]),
  ([(4,10)],[]),
  ([(4,8)],[]),
  ([(9,12)],[]),
  ([(1,16)],[]),
  ([(13,16)],[]),
  ([(2,15)],[]),
  ([(9,15)],[]),
  ([(8,11)],[]),
  ([(1,3)],[]),
  ([(1,15)],[]),
]⟩
private theorem check45 : C8AdaptiveRimCover.Checked p45 cover45 43 := by
  constructor <;> decide +kernel

private def p47 : List (Fin 17) := [0,3,8,13,15]
private def cover47 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨3,13,(0,2),1,true,false⟩,⟨0,8,(0,3),0,false,true⟩,⟨3,13,(0,4),1,false,false⟩,⟨8,15,(0,5),3,true,false⟩,⟨3,15,(0,6),3,false,false⟩,⟨0,13,(0,8),0,false,true⟩,⟨8,13,(0,9),1,false,false⟩,⟨8,15,(0,11),3,false,false⟩,⟨3,15,(0,13),3,true,true⟩,⟨3,13,(0,15),3,true,false⟩,⟨3,13,(1,3),0,false,false⟩,⟨0,8,(1,4),1,false,true⟩,⟨3,15,(1,5),2,false,false⟩,⟨8,15,(1,6),2,true,false⟩,⟨0,3,(1,7),1,false,false⟩,⟨0,13,(1,9),1,false,true⟩,⟨8,15,(1,10),2,false,false⟩,⟨3,15,(1,12),2,true,true⟩,⟨0,3,(1,14),3,true,true⟩,⟨3,13,(1,16),2,true,false⟩,⟨3,15,(2,4),1,false,false⟩,⟨0,8,(2,5),2,false,true⟩,⟨0,3,(2,6),2,false,false⟩,⟨8,15,(2,7),1,true,false⟩,⟨0,13,(2,10),2,false,true⟩,⟨3,15,(2,11),1,true,true⟩,⟨0,3,(2,13),4,true,true⟩,⟨13,15,(2,14),1,false,false⟩,⟨0,13,(2,16),2,false,false⟩,⟨0,8,(3,6),3,false,true⟩,⟨8,15,(3,8),0,false,false⟩,⟨0,13,(3,11),3,false,true⟩,⟨0,3,(3,12),5,true,false⟩,⟨8,15,(3,15),5,true,false⟩,⟨0,8,(4,7),4,false,true⟩,⟨3,13,(4,9),1,false,true⟩,⟨8,13,(4,12),4,true,true⟩,⟨0,3,(4,13),4,true,false⟩,⟨8,15,(4,16),4,true,false⟩,⟨0,8,(5,8),5,false,false⟩,⟨3,13,(5,10),2,false,true⟩,⟨8,13,(5,11),3,true,true⟩,⟨8,15,(5,13),3,true,true⟩,⟨0,3,(5,14),3,true,false⟩,⟨3,13,(5,16),2,false,false⟩,⟨8,13,(6,10),2,true,true⟩,⟨3,13,(6,11),3,false,true⟩,⟨8,15,(6,12),2,true,true⟩,⟨0,8,(6,14),3,true,true⟩,⟨3,13,(6,15),3,false,false⟩,⟨8,13,(7,9),1,true,true⟩,⟨8,15,(7,11),1,true,true⟩,⟨3,13,(7,12),4,false,true⟩,⟨0,8,(7,13),4,true,true⟩,⟨3,15,(7,16),4,false,false⟩,⟨8,15,(8,10),0,false,true⟩,⟨0,8,(8,12),5,true,false⟩,⟨3,13,(8,13),5,false,false⟩,⟨8,15,(9,11),1,false,true⟩,⟨0,8,(9,13),4,true,false⟩,⟨13,15,(9,14),4,true,true⟩,⟨8,15,(10,12),2,false,true⟩,⟨0,8,(10,14),3,true,false⟩,⟨0,13,(10,15),2,true,true⟩,⟨8,13,(10,16),2,false,false⟩,⟨8,15,(11,13),3,false,true⟩,⟨0,13,(11,14),3,true,true⟩,⟨8,13,(11,15),3,false,false⟩,⟨0,15,(11,16),1,true,true⟩,⟨8,15,(12,14),4,false,true⟩,⟨8,15,(12,16),4,false,false⟩,⟨8,15,(13,15),5,false,false⟩,⟨3,15,(14,16),4,true,true⟩],[
  ([(0,12),(4,10)],[.inl ((0,12),(4,10),C8RimCover.word 0 1 2 3 4 10 11 12)]),
  ([(1,13),(2,8)],[.inl ((1,13),(2,8),C8RimCover.word 1 2 8 9 10 11 12 13)]),
  ([(3,5),(4,15)],[.inl ((3,5),(4,15),C8RimCover.word 4 5 3 2 1 0 16 15)]),
  ([(7,15),(1,15)],[.inl ((7,15),(1,15),C8RimCover.word 1 2 3 4 5 6 7 15)]),
  ([(8,16)],[]),
  ([(3,7)],[]),
  ([(6,9)],[]),
  ([(5,7)],[]),
  ([(3,16)],[]),
  ([(6,8)],[]),
  ([(9,15)],[]),
  ([(4,6)],[]),
  ([(10,13)],[]),
  ([(3,14)],[]),
  ([(4,8)],[]),
  ([(0,14)],[]),
  ([(3,9)],[]),
  ([(9,12)],[]),
  ([(2,15)],[]),
  ([(5,9)],[]),
  ([(8,11)],[]),
  ([(7,10)],[]),
  ([(8,14)],[]),
  ([(13,16)],[]),
  ([(12,15)],[]),
]⟩
private theorem check47 : C8AdaptiveRimCover.Checked p47 cover47 43 := by
  constructor <;> decide +kernel

private def p48 : List (Fin 17) := [0,3,10,12,15]
private def cover48 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨3,12,(0,3),0,false,false⟩,⟨0,10,(0,5),0,false,true⟩,⟨3,15,(0,6),3,false,false⟩,⟨3,10,(0,8),3,true,true⟩,⟨12,15,(0,9),3,true,false⟩,⟨3,10,(0,12),3,true,false⟩,⟨10,15,(0,13),3,false,false⟩,⟨3,12,(0,14),3,true,false⟩,⟨0,10,(0,15),0,false,false⟩,⟨3,15,(1,5),2,false,false⟩,⟨0,10,(1,6),1,false,true⟩,⟨3,10,(1,7),2,true,true⟩,⟨3,12,(1,9),2,true,true⟩,⟨12,15,(1,10),2,true,false⟩,⟨10,15,(1,12),2,false,false⟩,⟨3,10,(1,13),2,true,false⟩,⟨12,15,(1,14),2,false,false⟩,⟨3,12,(1,15),2,true,false⟩,⟨0,12,(1,16),1,false,false⟩,⟨3,15,(2,4),1,false,false⟩,⟨3,10,(2,6),1,true,true⟩,⟨0,10,(2,7),2,false,true⟩,⟨3,12,(2,8),1,true,true⟩,⟨12,15,(2,11),1,true,false⟩,⟨12,15,(2,13),1,false,false⟩,⟨3,10,(2,14),1,true,false⟩,⟨0,12,(2,15),2,false,false⟩,⟨3,12,(2,16),1,true,false⟩,⟨3,10,(3,5),0,false,true⟩,⟨3,12,(3,7),0,false,true⟩,⟨0,10,(3,8),3,false,true⟩,⟨12,15,(3,12),0,false,false⟩,⟨0,12,(3,14),3,false,false⟩,⟨3,10,(3,15),0,false,false⟩,⟨3,10,(4,6),1,false,true⟩,⟨3,12,(4,8),1,false,true⟩,⟨0,10,(4,9),4,false,true⟩,⟨0,12,(4,13),4,false,false⟩,⟨3,12,(4,16),1,false,false⟩,⟨3,10,(5,7),2,false,true⟩,⟨3,12,(5,9),2,false,true⟩,⟨0,10,(5,10),5,false,false⟩,⟨3,10,(5,13),2,false,false⟩,⟨0,3,(5,14),3,true,false⟩,⟨3,10,(6,8),3,false,true⟩,⟨3,12,(6,10),3,false,true⟩,⟨10,12,(6,11),4,true,true⟩,⟨3,10,(6,12),3,false,false⟩,⟨10,15,(6,14),4,true,true⟩,⟨0,3,(6,15),2,true,false⟩,⟨3,10,(7,9),4,false,true⟩,⟨3,12,(7,11),4,false,true⟩,⟨10,15,(7,13),3,true,true⟩,⟨12,15,(7,15),5,true,false⟩,⟨3,15,(7,16),4,false,false⟩,⟨3,10,(8,10),5,false,false⟩,⟨10,15,(8,12),2,true,true⟩,⟨12,15,(8,14),4,true,true⟩,⟨12,15,(8,16),4,true,false⟩,⟨10,15,(9,11),1,true,true⟩,⟨12,15,(9,13),3,true,true⟩,⟨0,12,(9,15),2,true,true⟩,⟨0,10,(10,12),5,true,false⟩,⟨0,12,(10,14),3,true,true⟩,⟨3,10,(10,15),5,true,false⟩,⟨0,12,(11,13),4,true,true⟩,⟨10,12,(11,16),1,false,false⟩,⟨0,10,(12,14),3,true,false⟩,⟨3,12,(12,15),5,true,false⟩,⟨0,10,(13,15),2,true,false⟩,⟨3,12,(13,16),4,true,false⟩,⟨10,15,(14,16),4,false,false⟩],[
  ([(4,7)],[]),
  ([(10,16)],[]),
  ([(12,16)],[]),
  ([(5,11)],[]),
  ([(2,5)],[]),
  ([(9,12)],[]),
  ([(0,11)],[]),
  ([(1,3)],[]),
  ([(0,4)],[]),
  ([(0,2)],[]),
  ([(4,10)],[]),
  ([(11,15)],[]),
  ([(8,11)],[]),
  ([(3,6)],[]),
  ([(3,16)],[]),
  ([(5,8),(7,12)],[.inl ((5,8),(7,12),C8RimCover.word 5 6 7 12 11 10 9 8)]),
  ([(6,9),(8,13)],[.inl ((6,9),(8,13),C8RimCover.word 6 7 8 13 12 11 10 9)]),
  ([(4,15),(9,14)],[.inl ((4,15),(9,14),C8RimCover.word 4 5 6 7 8 9 14 15)]),
  ([(3,9)],[]),
  ([(7,10)],[]),
  ([(5,16)],[]),
  ([(10,13),(2,10)],[.inl ((10,13),(2,10),C8RimCover.word 13 14 15 16 0 1 2 10)]),
  ([(3,11),(11,14)],[.inl ((3,11),(11,14),C8RimCover.word 14 15 16 0 1 2 3 11)]),
  ([(1,4),(4,12)],[.inl ((1,4),(4,12),C8RimCover.word 12 13 14 15 16 0 1 4)]),
]⟩
private theorem check48 : C8AdaptiveRimCover.Checked p48 cover48 43 := by
  constructor <;> decide +kernel

private def p49 : List (Fin 17) := [0,3,10,13,15]
private def cover49 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨3,13,(0,2),1,true,false⟩,⟨3,13,(0,4),1,false,false⟩,⟨0,10,(0,5),0,false,true⟩,⟨3,15,(0,6),3,false,false⟩,⟨3,10,(0,8),3,true,true⟩,⟨10,13,(0,9),1,true,false⟩,⟨10,13,(0,11),1,false,false⟩,⟨3,10,(0,12),3,true,false⟩,⟨10,15,(0,13),3,false,false⟩,⟨3,13,(0,15),3,true,false⟩,⟨3,13,(1,3),0,false,false⟩,⟨3,15,(1,5),2,false,false⟩,⟨0,10,(1,6),1,false,true⟩,⟨3,10,(1,7),2,true,true⟩,⟨0,13,(1,9),1,false,true⟩,⟨10,13,(1,10),0,false,false⟩,⟨10,15,(1,12),2,false,false⟩,⟨3,10,(1,13),2,true,false⟩,⟨0,10,(1,14),1,false,false⟩,⟨3,13,(1,16),2,true,false⟩,⟨3,15,(2,4),1,false,false⟩,⟨3,10,(2,6),1,true,true⟩,⟨0,10,(2,7),2,false,true⟩,⟨0,13,(2,10),2,false,true⟩,⟨10,15,(2,11),1,false,false⟩,⟨0,10,(2,13),2,false,false⟩,⟨13,15,(2,14),1,false,false⟩,⟨0,13,(2,16),2,false,false⟩,⟨3,10,(3,5),0,false,true⟩,⟨3,13,(3,8),0,false,true⟩,⟨0,13,(3,11),3,false,true⟩,⟨0,10,(3,12),3,false,false⟩,⟨3,10,(3,15),0,false,false⟩,⟨3,10,(4,6),1,false,true⟩,⟨3,13,(4,9),1,false,true⟩,⟨0,13,(4,12),4,false,true⟩,⟨0,3,(4,13),4,true,false⟩,⟨0,15,(4,16),4,false,false⟩,⟨3,10,(5,7),2,false,true⟩,⟨3,13,(5,10),2,false,true⟩,⟨10,13,(5,13),5,true,false⟩,⟨0,3,(5,14),3,true,false⟩,⟨3,13,(5,16),2,false,false⟩,⟨3,10,(6,8),3,false,true⟩,⟨3,13,(6,11),3,false,true⟩,⟨10,13,(6,12),4,true,true⟩,⟨10,15,(6,14),4,true,true⟩,⟨3,13,(6,15),3,false,false⟩,⟨3,10,(7,9),4,false,true⟩,⟨10,13,(7,11),3,true,true⟩,⟨3,13,(7,12),4,false,true⟩,⟨10,15,(7,13),3,true,true⟩,⟨10,13,(7,15),3,true,false⟩,⟨3,15,(7,16),4,false,false⟩,⟨3,10,(8,10),5,false,false⟩,⟨10,15,(8,12),2,true,true⟩,⟨3,13,(8,13),5,false,false⟩,⟨0,10,(8,14),3,true,true⟩,⟨10,13,(8,16),2,true,false⟩,⟨10,15,(9,11),1,true,true⟩,⟨0,10,(9,13),4,true,true⟩,⟨13,15,(9,14),4,true,true⟩,⟨0,10,(10,12),5,true,false⟩,⟨3,10,(10,15),5,true,false⟩,⟨0,10,(11,13),4,true,false⟩,⟨0,13,(11,14),3,true,true⟩,⟨3,10,(11,16),4,true,false⟩,⟨0,10,(12,14),3,true,false⟩,⟨10,13,(12,16),2,false,false⟩,⟨3,13,(13,15),5,true,false⟩,⟨10,15,(14,16),4,false,false⟩],[
  ([(13,16),(2,15),(11,15),(0,3),(10,13)],[.inr ((13,16),(2,15),C8AdaptiveRow.word 0 16 13 14 15 2 3),.inr ((13,16),(11,15),C8AdaptiveRow.word 0 16 13 14 15 11 10),.inr ((13,16),(0,3),C8AdaptiveRow.word 3 0 16 13 12 11 10),.inr ((13,16),(10,13),C8AdaptiveRow.word 3 2 1 0 16 13 10),.inr ((2,15),(11,15),C8AdaptiveRow.word 0 1 2 15 11 12 13),.inr ((2,15),(0,3),C8AdaptiveRow.word 3 0 1 2 15 14 13),.inr ((2,15),(10,13),C8AdaptiveRow.word 0 1 2 15 14 13 10),.inr ((11,15),(0,3),C8AdaptiveRow.word 3 0 16 15 11 12 13),.inr ((11,15),(10,13),C8AdaptiveRow.word 0 16 15 11 12 13 10),.inr ((0,3),(10,13),C8AdaptiveRow.word 3 0 16 15 14 13 10)]),
  ([(0,14),(4,15)],[.inr ((0,14),(4,15),C8AdaptiveRow.word 3 4 15 16 0 14 13)]),
  ([(1,15),(10,16)],[.inr ((1,15),(10,16),C8AdaptiveRow.word 10 16 0 1 15 14 13)]),
  ([(12,15),(10,14)],[.inr ((12,15),(10,14),C8AdaptiveRow.word 0 16 15 12 13 14 10)]),
  ([(3,9),(3,14)],[.inr ((3,9),(3,14),C8AdaptiveRow.word 0 16 15 14 3 9 10)]),
  ([(4,10),(3,16)],[.inr ((4,10),(3,16),C8AdaptiveRow.word 10 4 3 16 15 14 13)]),
  ([(4,8),(6,9),(3,6),(9,12)],[.inr ((4,8),(6,9),C8AdaptiveRow.word 3 4 8 7 6 9 10),.inr ((4,8),(3,6),C8AdaptiveRow.word 3 6 5 4 8 9 10),.inr ((4,8),(9,12),C8AdaptiveRow.word 3 4 8 9 12 11 10),.inr ((6,9),(3,6),C8AdaptiveRow.word 0 1 2 3 6 9 10),.inr ((6,9),(9,12),C8AdaptiveRow.word 3 4 5 6 9 12 13),.inr ((3,6),(9,12),C8AdaptiveRow.word 3 6 7 8 9 12 13)]),
  ([(2,5),(5,11),(5,8),(3,7)],[.inr ((2,5),(5,11),C8AdaptiveRow.word 0 1 2 5 11 12 13),.inr ((2,5),(5,8),C8AdaptiveRow.word 0 1 2 5 8 9 10),.inr ((2,5),(3,7),C8AdaptiveRow.word 0 1 2 5 6 7 3),.inr ((5,11),(5,8),C8AdaptiveRow.word 10 9 8 5 11 12 13),.inl ((5,11),(3,7),C8RimCover.word 3 4 5 11 10 9 8 7),.inr ((5,8),(3,7),C8AdaptiveRow.word 3 7 6 5 8 9 10)]),
  ([(7,10),(5,9),(1,4),(4,7)],[.inr ((7,10),(5,9),C8AdaptiveRow.word 3 4 5 9 8 7 10),.inr ((7,10),(1,4),C8AdaptiveRow.word 0 1 4 5 6 7 10),.inr ((7,10),(4,7),C8AdaptiveRow.word 0 1 2 3 4 7 10),.inr ((5,9),(1,4),C8AdaptiveRow.word 3 2 1 4 5 9 10),.inr ((5,9),(4,7),C8AdaptiveRow.word 3 4 7 6 5 9 10),.inr ((1,4),(4,7),C8AdaptiveRow.word 0 1 4 7 8 9 10)]),
  ([(2,8),(8,11),(6,10),(9,15)],[.inr ((2,8),(8,11),C8AdaptiveRow.word 0 1 2 8 11 12 13),.inl ((2,8),(6,10),C8RimCover.word 2 3 4 5 6 10 9 8),.inr ((2,8),(9,15),C8AdaptiveRow.word 0 16 15 9 8 2 3),.inr ((8,11),(6,10),C8AdaptiveRow.word 10 6 7 8 11 12 13),.inr ((8,11),(9,15),C8AdaptiveRow.word 0 16 15 9 8 11 10),.inr ((6,10),(9,15),C8AdaptiveRow.word 3 4 5 6 10 9 15)]),
]⟩
private theorem check49 : C8AdaptiveRimCover.Checked p49 cover49 43 := by
  constructor <;> decide +kernel

private def p54 : List (Fin 17) := [0,5,7,9,12]
private def cover54 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨0,7,(0,2),0,false,true⟩,⟨0,9,(0,4),0,false,true⟩,⟨5,12,(0,5),0,false,false⟩,⟨9,12,(0,9),0,false,false⟩,⟨5,12,(0,12),5,true,false⟩,⟨0,9,(0,14),0,false,false⟩,⟨0,7,(1,3),1,false,true⟩,⟨0,9,(1,5),1,false,true⟩,⟨5,7,(1,6),4,true,true⟩,⟨0,5,(1,9),1,false,false⟩,⟨5,9,(1,10),4,true,false⟩,⟨5,12,(1,13),4,true,false⟩,⟨0,12,(1,16),1,false,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨0,9,(2,6),2,false,true⟩,⟨5,9,(2,7),3,true,true⟩,⟨0,5,(2,8),2,false,false⟩,⟨5,12,(2,10),3,true,true⟩,⟨5,9,(2,11),3,true,false⟩,⟨5,12,(2,14),3,true,false⟩,⟨0,12,(2,15),2,false,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨5,9,(3,6),2,true,true⟩,⟨0,9,(3,7),3,false,true⟩,⟨7,9,(3,8),4,true,true⟩,⟨5,12,(3,9),2,true,true⟩,⟨7,12,(3,11),4,true,true⟩,⟨5,9,(3,12),2,true,false⟩,⟨0,12,(3,14),3,false,false⟩,⟨5,12,(3,15),2,true,false⟩,⟨0,7,(3,16),1,true,true⟩,⟨0,7,(4,6),4,false,true⟩,⟨5,12,(4,8),1,true,true⟩,⟨7,12,(4,10),3,true,true⟩,⟨9,12,(4,12),5,true,false⟩,⟨5,9,(4,13),1,true,false⟩,⟨0,7,(4,15),2,true,true⟩,⟨5,12,(4,16),1,true,false⟩,⟨5,12,(5,7),0,false,true⟩,⟨7,12,(5,9),2,true,true⟩,⟨9,12,(5,11),4,true,true⟩,⟨9,12,(5,13),4,true,false⟩,⟨5,9,(5,14),0,false,false⟩,⟨0,9,(5,16),1,true,true⟩,⟨7,12,(6,8),1,true,true⟩,⟨9,12,(6,10),3,true,true⟩,⟨5,7,(6,11),1,false,false⟩,⟨9,12,(6,14),3,true,false⟩,⟨0,9,(6,15),2,true,true⟩,⟨5,12,(7,9),2,false,true⟩,⟨5,9,(7,12),2,false,false⟩,⟨9,12,(7,15),2,true,false⟩,⟨5,12,(8,10),3,false,true⟩,⟨5,9,(8,11),3,false,false⟩,⟨7,9,(8,13),1,false,false⟩,⟨5,12,(8,14),3,false,false⟩,⟨9,12,(8,16),1,true,false⟩,⟨5,12,(9,11),4,false,true⟩,⟨0,9,(9,12),5,true,false⟩,⟨5,12,(9,13),4,false,false⟩,⟨0,7,(9,14),3,true,false⟩,⟨7,12,(9,15),2,false,false⟩,⟨5,12,(10,12),5,false,false⟩,⟨0,9,(10,13),4,true,false⟩,⟨7,12,(10,14),3,false,false⟩,⟨0,7,(10,15),2,true,false⟩,⟨9,12,(10,16),1,false,false⟩,⟨7,12,(11,13),4,false,false⟩,⟨0,9,(11,14),3,true,false⟩,⟨9,12,(11,15),2,false,false⟩,⟨0,7,(11,16),1,true,false⟩,⟨0,9,(12,15),2,true,false⟩,⟨0,9,(13,16),1,true,false⟩],[
  ([(4,9),(1,12)],[.inl ((4,9),(1,12),C8RimCover.word 1 2 3 4 9 10 11 12)]),
  ([(2,13),(12,14)],[.inl ((2,13),(12,14),C8RimCover.word 12 13 2 1 0 16 15 14)]),
  ([(0,11),(5,10)],[.inl ((0,11),(5,10),C8RimCover.word 0 1 2 3 4 5 10 11)]),
  ([(7,16),(7,10)],[.inl ((7,16),(7,10),C8RimCover.word 10 11 12 13 14 15 16 7)]),
  ([(7,11)],[]),
  ([(1,14)],[]),
  ([(6,9)],[]),
  ([(14,16)],[]),
  ([(2,16)],[]),
  ([(5,8)],[]),
  ([(7,13)],[]),
  ([(12,16)],[]),
  ([(0,15)],[]),
  ([(2,5)],[]),
  ([(13,15)],[]),
  ([(6,12)],[]),
  ([(1,15)],[]),
  ([(0,13)],[]),
  ([(1,4)],[]),
  ([(4,7)],[]),
  ([(0,6)],[]),
  ([(0,3)],[]),
  ([(0,8)],[]),
  ([(1,7)],[]),
  ([(8,12)],[]),
]⟩
private theorem check54 : C8AdaptiveRimCover.Checked p54 cover54 43 := by
  constructor <;> decide +kernel

private def p56 : List (Fin 17) := [0,5,7,10,12]
private def cover56 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨0,7,(0,2),0,false,true⟩,⟨5,12,(0,5),0,false,false⟩,⟨5,12,(0,12),5,true,false⟩,⟨0,10,(0,15),0,false,false⟩,⟨0,7,(1,3),1,false,true⟩,⟨5,7,(1,6),4,true,true⟩,⟨5,10,(1,9),4,true,true⟩,⟨5,12,(1,13),4,true,false⟩,⟨0,10,(1,14),1,false,false⟩,⟨0,12,(1,16),1,false,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨0,10,(2,7),2,false,true⟩,⟨5,10,(2,8),3,true,true⟩,⟨7,10,(2,10),5,true,false⟩,⟨0,10,(2,13),2,false,false⟩,⟨5,12,(2,14),3,true,false⟩,⟨0,12,(2,15),2,false,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨5,10,(3,7),2,true,true⟩,⟨0,10,(3,8),3,false,true⟩,⟨7,10,(3,9),4,true,true⟩,⟨7,12,(3,11),4,true,true⟩,⟨0,10,(3,12),3,false,false⟩,⟨0,12,(3,14),3,false,false⟩,⟨5,12,(3,15),2,true,false⟩,⟨0,7,(3,16),1,true,true⟩,⟨5,10,(4,6),1,true,true⟩,⟨7,10,(4,8),3,true,true⟩,⟨0,10,(4,9),4,false,true⟩,⟨7,12,(4,10),3,true,true⟩,⟨7,10,(4,12),3,true,false⟩,⟨0,12,(4,13),4,false,false⟩,⟨0,7,(4,15),2,true,true⟩,⟨5,12,(4,16),1,true,false⟩,⟨5,12,(5,7),0,false,true⟩,⟨7,12,(5,9),2,true,true⟩,⟨0,10,(5,10),5,false,false⟩,⟨7,10,(5,13),2,true,false⟩,⟨0,7,(5,14),3,true,true⟩,⟨7,12,(6,8),1,true,true⟩,⟨10,12,(6,11),4,true,true⟩,⟨7,10,(6,14),1,true,false⟩,⟨5,12,(7,9),2,false,true⟩,⟨0,7,(7,12),5,true,false⟩,⟨5,10,(7,13),2,false,false⟩,⟨7,10,(7,15),0,false,false⟩,⟨5,12,(8,10),3,false,true⟩,⟨5,10,(8,12),3,false,false⟩,⟨0,7,(8,13),4,true,false⟩,⟨7,10,(8,14),1,false,false⟩,⟨7,12,(8,16),1,false,false⟩,⟨5,12,(9,11),4,false,true⟩,⟨7,10,(9,13),2,false,false⟩,⟨0,7,(9,14),3,true,false⟩,⟨7,12,(9,15),2,false,false⟩,⟨5,12,(10,12),5,false,false⟩,⟨7,12,(10,14),3,false,false⟩,⟨0,7,(10,15),2,true,false⟩,⟨7,12,(11,13),4,false,false⟩,⟨10,12,(11,16),1,false,false⟩,⟨0,10,(12,14),3,true,false⟩,⟨0,10,(13,15),2,true,false⟩,⟨0,10,(14,16),1,true,false⟩],[
  ([(0,6),(11,15),(0,13)],[.inr ((0,6),(11,15),C8AdaptiveRow.word 5 6 0 16 15 11 10),.inr ((0,6),(0,13),C8AdaptiveRow.word 5 6 0 13 12 11 10),.inr ((11,15),(0,13),C8AdaptiveRow.word 10 11 15 16 0 13 12)]),
  ([(0,11),(6,15),(1,7)],[.inr ((0,11),(6,15),C8AdaptiveRow.word 5 6 15 16 0 11 10),.inr ((0,11),(1,7),C8AdaptiveRow.word 5 6 7 1 0 11 10),.inr ((6,15),(1,7),C8AdaptiveRow.word 5 6 15 16 0 1 7)]),
  ([(10,13),(7,16),(7,10),(0,14)],[.inl ((10,13),(7,16),C8RimCover.word 7 8 9 10 13 14 15 16),.inr ((10,13),(7,10),C8AdaptiveRow.word 0 16 15 14 13 10 7),.inr ((10,13),(0,14),C8AdaptiveRow.word 0 14 13 10 9 8 7),.inl ((7,16),(7,10),C8RimCover.word 10 11 12 13 14 15 16 7),.inr ((7,16),(0,14),C8AdaptiveRow.word 0 14 15 16 7 6 5),.inr ((7,10),(0,14),C8AdaptiveRow.word 0 14 13 12 11 10 7)]),
  ([(9,12),(0,8),(5,11),(2,11)],[.inl ((9,12),(0,8),C8RimCover.word 8 9 12 13 14 15 16 0),.inr ((9,12),(5,11),C8AdaptiveRow.word 7 6 5 11 10 9 12),.inr ((9,12),(2,11),C8AdaptiveRow.word 0 1 2 11 10 9 12),.inr ((0,8),(5,11),C8AdaptiveRow.word 0 8 7 6 5 11 10),.inr ((0,8),(2,11),C8AdaptiveRow.word 7 8 0 1 2 11 10),.inr ((5,11),(2,11),C8AdaptiveRow.word 0 1 2 11 5 6 7)]),
  ([(4,7),(2,6),(0,9),(6,12)],[.inr ((4,7),(2,6),C8AdaptiveRow.word 0 1 2 6 5 4 7),.inl ((4,7),(0,9),C8RimCover.word 0 1 2 3 4 7 8 9),.inr ((4,7),(6,12),C8AdaptiveRow.word 5 4 7 6 12 11 10),.inr ((2,6),(0,9),C8AdaptiveRow.word 5 6 2 1 0 9 10),.inr ((2,6),(6,12),C8AdaptiveRow.word 0 1 2 6 12 11 10),.inr ((0,9),(6,12),C8AdaptiveRow.word 0 9 10 11 12 6 5)]),
  ([(5,8),(1,10),(0,3)],[.inl ((5,8),(1,10),C8RimCover.word 1 2 3 4 5 8 9 10),.inr ((5,8),(0,3),C8AdaptiveRow.word 0 3 4 5 8 9 10),.inr ((1,10),(0,3),C8AdaptiveRow.word 0 3 2 1 10 11 12)]),
  ([(1,4),(12,15),(1,15)],[.inr ((1,4),(12,15),C8AdaptiveRow.word 5 4 1 0 16 15 12),.inr ((1,4),(1,15),C8AdaptiveRow.word 5 4 1 15 14 13 12),.inr ((12,15),(1,15),C8AdaptiveRow.word 5 4 3 2 1 15 12)]),
  ([(2,5),(6,9),(0,4)],[.inr ((2,5),(6,9),C8AdaptiveRow.word 0 1 2 5 6 9 10),.inr ((2,5),(0,4),C8AdaptiveRow.word 0 4 3 2 5 6 7),.inr ((6,9),(0,4),C8AdaptiveRow.word 0 4 5 6 9 8 7)]),
  ([(3,6),(7,11),(5,16)],[.inr ((3,6),(7,11),C8AdaptiveRow.word 5 4 3 6 7 11 10),.inr ((3,6),(5,16),C8AdaptiveRow.word 0 16 5 4 3 6 7),.inr ((7,11),(5,16),C8AdaptiveRow.word 0 16 5 6 7 11 10)]),
  ([(13,16),(10,16),(8,11),(11,14)],[.inr ((13,16),(10,16),C8AdaptiveRow.word 7 8 9 10 16 13 12),.inr ((13,16),(8,11),C8AdaptiveRow.word 0 16 13 12 11 8 7),.inr ((13,16),(11,14),C8AdaptiveRow.word 10 11 14 15 16 13 12),.inr ((10,16),(8,11),C8AdaptiveRow.word 0 16 10 9 8 11 12),.inr ((10,16),(11,14),C8AdaptiveRow.word 0 16 10 11 14 13 12),.inr ((8,11),(11,14),C8AdaptiveRow.word 0 16 15 14 11 8 7)]),
  ([(1,12),(1,5),(6,10)],[.inr ((1,12),(1,5),C8AdaptiveRow.word 7 6 5 1 12 11 10),.inr ((1,12),(6,10),C8AdaptiveRow.word 0 1 12 11 10 6 5),.inr ((1,5),(6,10),C8AdaptiveRow.word 0 1 5 6 10 11 12)]),
  ([(12,16),(2,16)],[.inr ((12,16),(2,16),C8AdaptiveRow.word 0 1 2 16 12 11 10)]),
]⟩
private theorem check56 : C8AdaptiveRimCover.Checked p56 cover56 43 := by
  constructor <;> decide +kernel

private def p58 : List (Fin 17) := [0,5,7,10,15]
private def cover58 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨5,15,(0,2),3,true,false⟩,⟨7,15,(0,4),3,true,false⟩,⟨0,10,(0,5),0,false,true⟩,⟨5,15,(0,8),3,false,false⟩,⟨0,7,(0,12),0,false,false⟩,⟨10,15,(0,13),3,false,false⟩,⟨5,15,(0,15),5,true,false⟩,⟨5,15,(1,3),2,true,false⟩,⟨7,15,(1,5),2,true,false⟩,⟨5,7,(1,6),4,true,true⟩,⟨5,15,(1,7),2,false,false⟩,⟨7,15,(1,9),2,false,false⟩,⟨10,15,(1,12),2,false,false⟩,⟨5,15,(1,14),4,true,true⟩,⟨5,15,(1,16),4,true,false⟩,⟨5,15,(2,4),1,true,false⟩,⟨7,15,(2,6),1,true,false⟩,⟨0,10,(2,7),2,false,true⟩,⟨7,15,(2,8),1,false,false⟩,⟨7,10,(2,10),5,true,false⟩,⟨10,15,(2,11),1,false,false⟩,⟨5,15,(2,13),3,true,true⟩,⟨7,15,(2,15),5,true,false⟩,⟨5,15,(3,5),0,false,false⟩,⟨7,15,(3,7),0,false,false⟩,⟨0,10,(3,8),3,false,true⟩,⟨7,10,(3,9),4,true,true⟩,⟨7,10,(3,11),4,true,false⟩,⟨5,15,(3,12),2,true,true⟩,⟨7,15,(3,14),4,true,true⟩,⟨7,15,(3,16),4,true,false⟩,⟨5,10,(4,6),1,true,true⟩,⟨7,10,(4,8),3,true,true⟩,⟨0,10,(4,9),4,false,true⟩,⟨7,10,(4,12),3,true,false⟩,⟨7,15,(4,13),3,true,true⟩,⟨0,7,(4,15),2,true,true⟩,⟨0,15,(4,16),4,false,false⟩,⟨0,7,(5,7),5,false,false⟩,⟨5,15,(5,10),0,false,true⟩,⟨7,10,(5,13),2,true,false⟩,⟨0,7,(5,14),3,true,true⟩,⟨7,15,(6,11),1,true,true⟩,⟨10,15,(6,14),4,true,true⟩,⟨7,15,(7,10),0,false,true⟩,⟨5,15,(7,12),2,false,true⟩,⟨10,15,(7,13),3,true,true⟩,⟨7,10,(7,15),0,false,false⟩,⟨7,15,(8,11),1,false,true⟩,⟨10,15,(8,12),2,true,true⟩,⟨5,15,(8,13),3,false,true⟩,⟨7,10,(8,14),1,false,false⟩,⟨10,15,(9,11),1,true,true⟩,⟨7,15,(9,12),2,false,true⟩,⟨7,10,(9,13),2,false,false⟩,⟨5,15,(9,14),4,false,true⟩,⟨0,10,(10,12),5,true,false⟩,⟨7,15,(10,13),3,false,true⟩,⟨5,15,(10,15),5,false,false⟩,⟨0,10,(11,13),4,true,false⟩,⟨7,15,(11,14),4,false,true⟩,⟨7,15,(11,16),4,false,false⟩,⟨0,10,(12,14),3,true,false⟩,⟨7,15,(12,15),5,false,false⟩,⟨0,10,(13,15),2,true,false⟩,⟨10,15,(14,16),4,false,false⟩],[
  ([(7,9)],[]),
  ([(5,9)],[]),
  ([(6,8)],[]),
  ([(1,15)],[]),
  ([(0,6)],[]),
  ([(0,14)],[]),
  ([(12,16)],[]),
  ([(10,16)],[]),
  ([(6,10)],[]),
  ([(11,15)],[]),
  ([(0,11)],[]),
  ([(5,16)],[]),
  ([(2,16),(8,16)],[.inl ((2,16),(8,16),C8RimCover.word 2 3 4 5 6 7 8 16)]),
  ([(6,15),(6,9)],[.inl ((6,15),(6,9),C8RimCover.word 9 10 11 12 13 14 15 6)]),
  ([(8,10),(9,15)],[.inl ((8,10),(9,15),C8RimCover.word 8 9 15 14 13 12 11 10)]),
  ([(7,16),(13,16)],[.inl ((7,16),(13,16),C8RimCover.word 7 8 9 10 11 12 13 16)]),
  ([(7,11),(10,14)],[.inl ((7,11),(10,14),C8RimCover.word 7 8 9 10 14 13 12 11)]),
  ([(4,7),(0,9)],[.inl ((4,7),(0,9),C8RimCover.word 0 1 2 3 4 7 8 9)]),
  ([(3,6),(1,10)],[.inl ((3,6),(1,10),C8RimCover.word 1 2 3 6 7 8 9 10)]),
  ([(5,8)],[]),
  ([(2,5),(3,15)],[.inl ((2,5),(3,15),C8RimCover.word 3 4 5 2 1 0 16 15)]),
  ([(0,3),(1,13)],[.inl ((0,3),(1,13),C8RimCover.word 1 2 3 0 16 15 14 13)]),
  ([(6,12),(2,14)],[.inl ((6,12),(2,14),C8RimCover.word 2 3 4 5 6 12 13 14)]),
  ([(5,11)],[]),
  ([(1,4)],[]),
  ([(4,10)],[]),
]⟩
private theorem check58 : C8AdaptiveRimCover.Checked p58 cover58 43 := by
  constructor <;> decide +kernel

private def p59 : List (Fin 17) := [0,5,7,12,14]
private def cover59 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨0,7,(0,2),0,false,true⟩,⟨5,14,(0,3),2,true,false⟩,⟨7,14,(0,5),2,true,false⟩,⟨7,14,(0,9),2,false,false⟩,⟨5,12,(0,12),5,true,false⟩,⟨5,14,(0,14),5,true,false⟩,⟨0,7,(1,3),1,false,true⟩,⟨5,14,(1,4),1,true,false⟩,⟨7,14,(1,6),1,true,false⟩,⟨0,5,(1,9),1,false,false⟩,⟨0,14,(1,10),1,false,true⟩,⟨12,14,(1,13),1,false,false⟩,⟨5,14,(1,15),4,true,false⟩,⟨0,12,(1,16),1,false,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨5,14,(2,5),0,false,false⟩,⟨7,14,(2,7),0,false,false⟩,⟨0,5,(2,8),2,false,false⟩,⟨5,12,(2,10),3,true,true⟩,⟨0,14,(2,11),2,false,true⟩,⟨7,14,(2,14),5,true,false⟩,⟨0,12,(2,15),2,false,false⟩,⟨5,14,(2,16),3,true,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨0,5,(3,7),3,false,false⟩,⟨5,12,(3,9),2,true,true⟩,⟨7,12,(3,11),4,true,true⟩,⟨0,14,(3,12),3,false,true⟩,⟨0,12,(3,14),3,false,false⟩,⟨7,14,(3,15),4,true,false⟩,⟨0,14,(3,16),3,false,false⟩,⟨0,7,(4,6),4,false,true⟩,⟨5,12,(4,8),1,true,true⟩,⟨7,12,(4,10),3,true,true⟩,⟨7,14,(4,12),3,true,true⟩,⟨0,14,(4,13),4,false,true⟩,⟨0,14,(4,15),4,false,false⟩,⟨7,14,(4,16),3,true,false⟩,⟨5,12,(5,7),0,false,true⟩,⟨7,12,(5,9),2,true,true⟩,⟨7,14,(5,11),2,true,true⟩,⟨0,14,(5,14),5,false,false⟩,⟨7,12,(6,8),1,true,true⟩,⟨7,14,(6,10),1,true,true⟩,⟨5,7,(6,11),1,false,false⟩,⟨7,14,(7,9),0,false,true⟩,⟨5,14,(7,11),2,false,true⟩,⟨0,7,(7,12),5,true,false⟩,⟨5,12,(7,15),2,false,false⟩,⟨7,14,(8,10),1,false,true⟩,⟨5,14,(8,12),3,false,true⟩,⟨12,14,(8,13),4,true,true⟩,⟨5,12,(8,14),3,false,false⟩,⟨7,12,(8,16),1,false,false⟩,⟨7,14,(9,11),2,false,true⟩,⟨5,14,(9,13),4,false,true⟩,⟨0,7,(9,14),3,true,false⟩,⟨7,12,(9,15),2,false,false⟩,⟨7,14,(10,12),3,false,true⟩,⟨7,12,(10,14),3,false,false⟩,⟨0,7,(10,15),2,true,false⟩,⟨7,14,(10,16),3,false,false⟩,⟨7,14,(11,13),4,false,true⟩,⟨7,14,(11,15),4,false,false⟩,⟨0,7,(11,16),1,true,false⟩,⟨7,14,(12,14),5,false,false⟩],[
  ([(5,8)],[]),
  ([(4,7)],[]),
  ([(6,12)],[]),
  ([(2,6)],[]),
  ([(12,16)],[]),
  ([(7,13)],[]),
  ([(14,16)],[]),
  ([(13,15)],[]),
  ([(1,7)],[]),
  ([(1,5)],[]),
  ([(0,13)],[]),
  ([(0,6)],[]),
  ([(5,13),(13,16)],[.inl ((5,13),(13,16),C8RimCover.word 16 0 1 2 3 4 5 13)]),
  ([(6,9),(6,15)],[.inl ((6,9),(6,15),C8RimCover.word 9 10 11 12 13 14 15 6)]),
  ([(6,14),(3,6)],[.inl ((6,14),(3,6),C8RimCover.word 14 15 16 0 1 2 3 6)]),
  ([(0,15),(5,16)],[.inl ((0,15),(5,16),C8RimCover.word 0 1 2 3 4 5 16 15)]),
  ([(1,14),(0,4)],[.inl ((1,14),(0,4),C8RimCover.word 1 2 3 4 0 16 15 14)]),
  ([(7,10),(7,16)],[.inl ((7,10),(7,16),C8RimCover.word 10 11 12 13 14 15 16 7)]),
  ([(10,13),(0,8)],[.inl ((10,13),(0,8),C8RimCover.word 8 9 10 13 14 15 16 0)]),
  ([(11,14)],[]),
  ([(12,15)],[]),
  ([(9,12),(5,10)],[.inl ((9,12),(5,10),C8RimCover.word 5 6 7 8 9 12 11 10)]),
  ([(8,11),(4,9)],[.inl ((8,11),(4,9),C8RimCover.word 4 5 6 7 8 11 10 9)]),
  ([(0,11),(3,8)],[.inl ((0,11),(3,8),C8RimCover.word 0 1 2 3 8 9 10 11)]),
  ([(1,12)],[]),
  ([(2,13)],[]),
]⟩
private theorem check59 : C8AdaptiveRimCover.Checked p59 cover59 43 := by
  constructor <;> decide +kernel

private def p60 : List (Fin 17) := [0,5,7,12,15]
private def cover60 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨5,15,(0,2),3,true,false⟩,⟨7,15,(0,4),3,true,false⟩,⟨5,12,(0,5),0,false,false⟩,⟨5,15,(0,8),3,false,false⟩,⟨12,15,(0,9),3,true,false⟩,⟨5,12,(0,12),5,true,false⟩,⟨5,15,(0,15),5,true,false⟩,⟨5,15,(1,3),2,true,false⟩,⟨7,15,(1,5),2,true,false⟩,⟨5,7,(1,6),4,true,true⟩,⟨5,15,(1,7),2,false,false⟩,⟨7,15,(1,9),2,false,false⟩,⟨12,15,(1,10),2,true,false⟩,⟨5,12,(1,13),4,true,false⟩,⟨12,15,(1,14),2,false,false⟩,⟨5,15,(1,16),4,true,false⟩,⟨5,15,(2,4),1,true,false⟩,⟨7,15,(2,6),1,true,false⟩,⟨7,15,(2,8),1,false,false⟩,⟨5,12,(2,10),3,true,true⟩,⟨12,15,(2,11),1,true,false⟩,⟨12,15,(2,13),1,false,false⟩,⟨5,12,(2,14),3,true,false⟩,⟨7,15,(2,15),5,true,false⟩,⟨5,15,(3,5),0,false,false⟩,⟨7,15,(3,7),0,false,false⟩,⟨5,12,(3,9),2,true,true⟩,⟨7,12,(3,11),4,true,true⟩,⟨12,15,(3,12),0,false,false⟩,⟨7,15,(3,14),4,true,true⟩,⟨5,12,(3,15),2,true,false⟩,⟨7,15,(3,16),4,true,false⟩,⟨0,7,(4,6),4,false,true⟩,⟨5,12,(4,8),1,true,true⟩,⟨7,12,(4,10),3,true,true⟩,⟨7,15,(4,13),3,true,true⟩,⟨0,7,(4,15),2,true,true⟩,⟨5,12,(4,16),1,true,false⟩,⟨5,12,(5,7),0,false,true⟩,⟨7,12,(5,9),2,true,true⟩,⟨5,15,(5,10),0,false,true⟩,⟨0,7,(5,14),3,true,true⟩,⟨7,12,(6,8),1,true,true⟩,⟨7,15,(6,11),1,true,true⟩,⟨5,12,(7,9),2,false,true⟩,⟨7,15,(7,10),0,false,true⟩,⟨5,15,(7,12),2,false,true⟩,⟨12,15,(7,15),5,true,false⟩,⟨5,12,(8,10),3,false,true⟩,⟨7,15,(8,11),1,false,true⟩,⟨5,15,(8,13),3,false,true⟩,⟨12,15,(8,14),4,true,true⟩,⟨12,15,(8,16),4,true,false⟩,⟨5,12,(9,11),4,false,true⟩,⟨7,15,(9,12),2,false,true⟩,⟨12,15,(9,13),3,true,true⟩,⟨5,15,(9,14),4,false,true⟩,⟨7,12,(9,15),2,false,false⟩,⟨5,12,(10,12),5,false,false⟩,⟨7,15,(10,13),3,false,true⟩,⟨7,12,(10,14),3,false,false⟩,⟨5,15,(10,15),5,false,false⟩,⟨7,12,(11,13),4,false,false⟩,⟨7,15,(11,14),4,false,true⟩,⟨7,15,(11,16),4,false,false⟩,⟨7,15,(12,15),5,false,false⟩],[
  ([(6,14),(2,7),(0,3)],[.inl ((6,14),(2,7),C8RimCover.word 6 7 2 1 0 16 15 14),.inl ((6,14),(0,3),C8RimCover.word 3 4 5 6 14 15 16 0),.inl ((2,7),(0,3),C8RimCover.word 0 1 2 7 6 5 4 3)]),
  ([(5,13),(2,5)],[.inl ((5,13),(2,5),C8RimCover.word 13 14 15 16 0 1 2 5)]),
  ([(4,12),(2,16)],[.inl ((4,12),(2,16),C8RimCover.word 2 3 4 12 13 14 15 16)]),
  ([(3,8),(10,16)],[.inl ((3,8),(10,16),C8RimCover.word 8 9 10 16 0 1 2 3)]),
  ([(7,13),(12,14)],[.inl ((7,13),(12,14),C8RimCover.word 7 8 9 10 11 12 14 13)]),
  ([(4,9),(0,11)],[.inl ((4,9),(0,11),C8RimCover.word 0 1 2 3 4 9 10 11)]),
  ([(11,15),(8,12)],[.inl ((11,15),(8,12),C8RimCover.word 8 9 10 11 15 14 13 12)]),
  ([(6,15),(6,9)],[.inl ((6,15),(6,9),C8RimCover.word 9 10 11 12 13 14 15 6)]),
  ([(7,16),(13,16)],[.inl ((7,16),(13,16),C8RimCover.word 7 8 9 10 11 12 13 16)]),
  ([(5,16)],[]),
  ([(13,15)],[]),
  ([(3,6)],[]),
  ([(0,6)],[]),
  ([(6,10)],[]),
  ([(4,7)],[]),
  ([(1,15)],[]),
  ([(5,11)],[]),
  ([(5,8)],[]),
  ([(7,11)],[]),
  ([(1,4)],[]),
  ([(14,16)],[]),
  ([(1,12)],[]),
  ([(0,14)],[]),
  ([(12,16)],[]),
  ([(6,12)],[]),
  ([(0,13)],[]),
]⟩
private theorem check60 : C8AdaptiveRimCover.Checked p60 cover60 43 := by
  constructor <;> decide +kernel

private def p61 : List (Fin 17) := [0,5,8,10,12]
private def cover61 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨0,8,(0,3),0,false,true⟩,⟨5,12,(0,5),0,false,false⟩,⟨8,12,(0,8),0,false,false⟩,⟨5,12,(0,12),5,true,false⟩,⟨0,8,(0,13),0,false,false⟩,⟨0,10,(0,15),0,false,false⟩,⟨0,8,(1,4),1,false,true⟩,⟨0,10,(1,6),1,false,true⟩,⟨5,8,(1,7),4,true,true⟩,⟨5,10,(1,9),4,true,true⟩,⟨0,8,(1,12),1,false,false⟩,⟨5,12,(1,13),4,true,false⟩,⟨0,10,(1,14),1,false,false⟩,⟨0,12,(1,16),1,false,false⟩,⟨0,8,(2,5),2,false,true⟩,⟨5,8,(2,6),3,true,true⟩,⟨0,10,(2,7),2,false,true⟩,⟨5,10,(2,8),3,true,true⟩,⟨5,12,(2,10),3,true,true⟩,⟨0,8,(2,11),2,false,false⟩,⟨0,10,(2,13),2,false,false⟩,⟨5,12,(2,14),3,true,false⟩,⟨0,12,(2,15),2,false,false⟩,⟨0,8,(3,6),3,false,true⟩,⟨5,10,(3,7),2,true,true⟩,⟨0,10,(3,8),3,false,true⟩,⟨5,12,(3,9),2,true,true⟩,⟨5,8,(3,11),2,true,false⟩,⟨8,12,(3,12),5,true,false⟩,⟨0,12,(3,14),3,false,false⟩,⟨5,12,(3,15),2,true,false⟩,⟨5,10,(4,6),1,true,true⟩,⟨0,8,(4,7),4,false,true⟩,⟨5,12,(4,8),1,true,true⟩,⟨8,10,(4,9),4,true,true⟩,⟨5,8,(4,12),1,true,false⟩,⟨8,12,(4,13),4,true,false⟩,⟨5,12,(4,16),1,true,false⟩,⟨5,12,(5,7),0,false,true⟩,⟨0,8,(5,8),5,false,false⟩,⟨8,12,(5,10),3,true,true⟩,⟨5,8,(5,13),0,false,false⟩,⟨8,12,(5,14),3,true,false⟩,⟨5,12,(6,8),1,false,true⟩,⟨8,12,(6,9),2,true,true⟩,⟨10,12,(6,11),4,true,true⟩,⟨5,8,(6,12),1,false,false⟩,⟨5,10,(6,14),1,false,false⟩,⟨8,12,(6,15),2,true,false⟩,⟨5,12,(7,9),2,false,true⟩,⟨5,8,(7,11),2,false,false⟩,⟨5,10,(7,13),2,false,false⟩,⟨5,12,(7,15),2,false,false⟩,⟨8,12,(7,16),1,true,false⟩,⟨5,12,(8,10),3,false,true⟩,⟨5,10,(8,12),3,false,false⟩,⟨5,12,(8,14),3,false,false⟩,⟨0,12,(8,16),1,true,true⟩,⟨5,12,(9,11),4,false,true⟩,⟨5,12,(9,13),4,false,false⟩,⟨8,10,(9,14),1,false,false⟩,⟨0,12,(9,15),2,true,true⟩,⟨5,12,(10,12),5,false,false⟩,⟨0,12,(10,14),3,true,true⟩,⟨8,12,(10,15),2,false,false⟩,⟨0,12,(11,13),4,true,true⟩,⟨8,12,(11,14),3,false,false⟩,⟨0,8,(11,15),2,true,false⟩,⟨10,12,(11,16),1,false,false⟩,⟨0,10,(12,14),3,true,false⟩,⟨0,8,(12,16),1,true,false⟩,⟨0,10,(13,15),2,true,false⟩,⟨0,10,(14,16),1,true,false⟩],[
  ([(8,13),(0,6)],[.inl ((8,13),(0,6),C8RimCover.word 6 7 8 13 14 15 16 0)]),
  ([(7,12),(4,15)],[.inl ((7,12),(4,15),C8RimCover.word 4 5 6 7 12 13 14 15)]),
  ([(7,10),(1,10)],[.inl ((7,10),(1,10),C8RimCover.word 1 2 3 4 5 6 7 10)]),
  ([(3,5),(4,10)],[.inl ((3,5),(4,10),C8RimCover.word 3 4 10 9 8 7 6 5)]),
  ([(0,11)],[]),
  ([(2,4)],[]),
  ([(5,16)],[]),
  ([(3,16)],[]),
  ([(12,15)],[]),
  ([(5,11)],[]),
  ([(1,3)],[]),
  ([(2,16)],[]),
  ([(8,11)],[]),
  ([(10,16)],[]),
  ([(13,16)],[]),
  ([(6,10)],[]),
  ([(10,13)],[]),
  ([(0,14)],[]),
  ([(1,5)],[]),
  ([(5,9)],[]),
  ([(0,4)],[]),
  ([(0,2)],[]),
  ([(0,9)],[]),
  ([(1,15)],[]),
  ([(9,12)],[]),
]⟩
private theorem check61 : C8AdaptiveRimCover.Checked p61 cover61 43 := by
  constructor <;> decide +kernel

private def p63 : List (Fin 17) := [0,5,8,10,15]
private def cover63 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨5,15,(0,2),3,true,false⟩,⟨0,8,(0,3),0,false,true⟩,⟨8,15,(0,5),3,true,false⟩,⟨5,15,(0,8),3,false,false⟩,⟨8,15,(0,11),3,false,false⟩,⟨10,15,(0,13),3,false,false⟩,⟨5,15,(0,15),5,true,false⟩,⟨5,15,(1,3),2,true,false⟩,⟨0,8,(1,4),1,false,true⟩,⟨8,15,(1,6),2,true,false⟩,⟨5,15,(1,7),2,false,false⟩,⟨5,10,(1,9),4,true,true⟩,⟨8,15,(1,10),2,false,false⟩,⟨10,15,(1,12),2,false,false⟩,⟨5,15,(1,14),4,true,true⟩,⟨5,15,(1,16),4,true,false⟩,⟨5,15,(2,4),1,true,false⟩,⟨0,8,(2,5),2,false,true⟩,⟨5,15,(2,6),1,false,false⟩,⟨8,15,(2,7),1,true,false⟩,⟨5,10,(2,8),3,true,true⟩,⟨5,8,(2,10),3,true,false⟩,⟨10,15,(2,11),1,false,false⟩,⟨5,15,(2,13),3,true,true⟩,⟨0,5,(2,15),2,true,true⟩,⟨5,15,(3,5),0,false,false⟩,⟨0,8,(3,6),3,false,true⟩,⟨5,10,(3,7),2,true,true⟩,⟨8,15,(3,8),0,false,false⟩,⟨5,8,(3,11),2,true,false⟩,⟨5,15,(3,12),2,true,true⟩,⟨0,5,(3,14),3,true,true⟩,⟨8,15,(3,15),5,true,false⟩,⟨5,10,(4,6),1,true,true⟩,⟨0,8,(4,7),4,false,true⟩,⟨8,10,(4,9),4,true,true⟩,⟨5,8,(4,12),1,true,false⟩,⟨0,5,(4,13),4,true,true⟩,⟨8,15,(4,16),4,true,false⟩,⟨0,8,(5,8),5,false,false⟩,⟨5,15,(5,10),0,false,true⟩,⟨8,15,(5,13),3,true,true⟩,⟨5,15,(6,11),1,false,true⟩,⟨8,15,(6,12),2,true,true⟩,⟨10,15,(6,14),4,true,true⟩,⟨8,15,(7,11),1,true,true⟩,⟨5,15,(7,12),2,false,true⟩,⟨10,15,(7,13),3,true,true⟩,⟨0,10,(7,15),2,true,true⟩,⟨8,15,(8,10),0,false,true⟩,⟨10,15,(8,12),2,true,true⟩,⟨5,15,(8,13),3,false,true⟩,⟨0,10,(8,14),3,true,true⟩,⟨10,15,(9,11),1,true,true⟩,⟨0,10,(9,13),4,true,true⟩,⟨8,10,(9,14),1,false,false⟩,⟨8,15,(10,12),2,false,true⟩,⟨0,8,(10,14),3,true,false⟩,⟨5,15,(10,15),5,false,false⟩,⟨8,15,(11,13),3,false,true⟩,⟨0,8,(11,15),2,true,false⟩,⟨0,15,(11,16),1,true,true⟩,⟨8,15,(12,14),4,false,true⟩,⟨8,15,(12,16),4,false,false⟩,⟨8,15,(13,15),5,false,false⟩,⟨10,15,(14,16),4,false,false⟩],[
  ([(0,4)],[]),
  ([(6,8)],[]),
  ([(6,10)],[]),
  ([(3,16)],[]),
  ([(0,14)],[]),
  ([(10,16)],[]),
  ([(5,9)],[]),
  ([(9,15)],[]),
  ([(7,9)],[]),
  ([(5,16)],[]),
  ([(1,15)],[]),
  ([(4,15)],[]),
  ([(13,16),(7,16)],[.inl ((13,16),(7,16),C8RimCover.word 7 8 9 10 11 12 13 16)]),
  ([(8,16),(2,16)],[.inl ((8,16),(2,16),C8RimCover.word 2 3 4 5 6 7 8 16)]),
  ([(0,9),(6,9)],[.inl ((0,9),(6,9),C8RimCover.word 0 1 2 3 4 5 6 9)]),
  ([(5,7),(0,6)],[.inl ((5,7),(0,6),C8RimCover.word 0 1 2 3 4 5 7 6)]),
  ([(4,8),(1,5)],[.inl ((4,8),(1,5),C8RimCover.word 1 2 3 4 8 7 6 5)]),
  ([(7,10),(6,15)],[.inl ((7,10),(6,15),C8RimCover.word 6 7 10 11 12 13 14 15)]),
  ([(9,12),(5,14)],[.inl ((9,12),(5,14),C8RimCover.word 5 6 7 8 9 12 13 14)]),
  ([(8,11)],[]),
  ([(11,14),(1,13)],[.inl ((11,14),(1,13),C8RimCover.word 11 12 13 1 0 16 15 14)]),
  ([(12,15),(2,14)],[.inl ((12,15),(2,14),C8RimCover.word 12 13 14 2 1 0 16 15)]),
  ([(5,11),(0,12)],[.inl ((5,11),(0,12),C8RimCover.word 0 1 2 3 4 5 11 12)]),
  ([(3,9)],[]),
  ([(4,10)],[]),
  ([(10,13)],[]),
]⟩
private theorem check63 : C8AdaptiveRimCover.Checked p63 cover63 43 := by
  constructor <;> decide +kernel

private def p67 : List (Fin 17) := [0,5,10,12,14]
private def cover67 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨5,14,(0,3),2,true,false⟩,⟨5,12,(0,5),0,false,false⟩,⟨10,14,(0,8),2,true,false⟩,⟨0,14,(0,9),0,false,true⟩,⟨10,14,(0,12),2,false,false⟩,⟨5,14,(0,14),5,true,false⟩,⟨0,10,(0,15),0,false,false⟩,⟨5,14,(1,4),1,true,false⟩,⟨5,14,(1,6),1,false,false⟩,⟨10,14,(1,9),1,true,false⟩,⟨0,14,(1,10),1,false,true⟩,⟨12,14,(1,13),1,false,false⟩,⟨0,10,(1,14),1,false,false⟩,⟨5,14,(1,15),4,true,false⟩,⟨0,12,(1,16),1,false,false⟩,⟨5,14,(2,5),0,false,false⟩,⟨0,10,(2,7),2,false,true⟩,⟨5,10,(2,8),3,true,true⟩,⟨10,14,(2,10),0,false,false⟩,⟨0,14,(2,11),2,false,true⟩,⟨0,10,(2,13),2,false,false⟩,⟨5,12,(2,14),3,true,false⟩,⟨0,12,(2,15),2,false,false⟩,⟨5,14,(2,16),3,true,false⟩,⟨5,10,(3,7),2,true,true⟩,⟨0,10,(3,8),3,false,true⟩,⟨5,12,(3,9),2,true,true⟩,⟨5,14,(3,11),2,true,true⟩,⟨0,14,(3,12),3,false,true⟩,⟨0,12,(3,14),3,false,false⟩,⟨5,12,(3,15),2,true,false⟩,⟨0,14,(3,16),3,false,false⟩,⟨5,10,(4,6),1,true,true⟩,⟨5,12,(4,8),1,true,true⟩,⟨0,10,(4,9),4,false,true⟩,⟨5,14,(4,10),1,true,true⟩,⟨0,14,(4,13),4,false,true⟩,⟨0,14,(4,15),4,false,false⟩,⟨5,12,(4,16),1,true,false⟩,⟨5,12,(5,7),0,false,true⟩,⟨5,14,(5,9),0,false,true⟩,⟨0,10,(5,10),5,false,false⟩,⟨10,14,(5,14),5,true,false⟩,⟨5,12,(6,8),1,false,true⟩,⟨5,14,(6,10),1,false,true⟩,⟨10,12,(6,11),4,true,true⟩,⟨5,10,(6,14),1,false,false⟩,⟨10,14,(6,15),4,true,false⟩,⟨5,12,(7,9),2,false,true⟩,⟨5,14,(7,11),2,false,true⟩,⟨10,14,(7,12),3,true,true⟩,⟨5,10,(7,13),2,false,false⟩,⟨5,12,(7,15),2,false,false⟩,⟨10,14,(7,16),3,true,false⟩,⟨5,12,(8,10),3,false,true⟩,⟨10,14,(8,11),2,true,true⟩,⟨5,14,(8,12),3,false,true⟩,⟨12,14,(8,13),4,true,true⟩,⟨5,12,(8,14),3,false,false⟩,⟨5,14,(8,16),3,false,false⟩,⟨5,12,(9,11),4,false,true⟩,⟨5,14,(9,13),4,false,true⟩,⟨5,14,(9,15),4,false,false⟩,⟨5,12,(10,12),5,false,false⟩,⟨5,14,(10,14),5,false,false⟩,⟨0,14,(10,16),1,true,true⟩,⟨0,12,(11,13),4,true,true⟩,⟨0,14,(11,15),2,true,true⟩,⟨10,12,(11,16),1,false,false⟩,⟨0,10,(12,14),3,true,false⟩,⟨0,10,(13,15),2,true,false⟩,⟨10,14,(13,16),3,false,false⟩,⟨0,10,(14,16),1,true,false⟩],[
  ([(9,14),(0,6)],[.inl ((9,14),(0,6),C8RimCover.word 6 7 8 9 14 15 16 0)]),
  ([(10,15),(1,7)],[.inl ((10,15),(1,7),C8RimCover.word 7 8 9 10 15 16 0 1)]),
  ([(0,2),(1,12)],[.inl ((0,2),(1,12),C8RimCover.word 1 2 0 16 15 14 13 12)]),
  ([(4,12),(12,15)],[.inl ((4,12),(12,15),C8RimCover.word 15 16 0 1 2 3 4 12)]),
  ([(0,13)],[]),
  ([(11,14)],[]),
  ([(6,9)],[]),
  ([(5,11)],[]),
  ([(3,6)],[]),
  ([(5,16)],[]),
  ([(1,5)],[]),
  ([(4,7)],[]),
  ([(9,12)],[]),
  ([(3,5)],[]),
  ([(5,8)],[]),
  ([(6,12)],[]),
  ([(12,16)],[]),
  ([(1,3)],[]),
  ([(2,4)],[]),
  ([(5,13)],[]),
  ([(7,10)],[]),
  ([(0,4)],[]),
  ([(0,11)],[]),
  ([(2,6)],[]),
  ([(10,13)],[]),
]⟩
private theorem check67 : C8AdaptiveRimCover.Checked p67 cover67 43 := by
  constructor <;> decide +kernel

private def p68 : List (Fin 17) := [0,5,10,12,15]
private def cover68 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨5,15,(0,2),3,true,false⟩,⟨5,12,(0,5),0,false,false⟩,⟨5,15,(0,8),3,false,false⟩,⟨12,15,(0,9),3,true,false⟩,⟨5,12,(0,12),5,true,false⟩,⟨10,15,(0,13),3,false,false⟩,⟨5,15,(0,15),5,true,false⟩,⟨5,15,(1,3),2,true,false⟩,⟨0,10,(1,6),1,false,true⟩,⟨5,15,(1,7),2,false,false⟩,⟨5,10,(1,9),4,true,true⟩,⟨12,15,(1,10),2,true,false⟩,⟨10,15,(1,12),2,false,false⟩,⟨5,12,(1,13),4,true,false⟩,⟨12,15,(1,14),2,false,false⟩,⟨5,15,(1,16),4,true,false⟩,⟨5,15,(2,4),1,true,false⟩,⟨5,15,(2,6),1,false,false⟩,⟨0,10,(2,7),2,false,true⟩,⟨5,10,(2,8),3,true,true⟩,⟨5,12,(2,10),3,true,true⟩,⟨12,15,(2,11),1,true,false⟩,⟨12,15,(2,13),1,false,false⟩,⟨5,12,(2,14),3,true,false⟩,⟨0,12,(2,15),2,false,false⟩,⟨5,15,(3,5),0,false,false⟩,⟨5,10,(3,7),2,true,true⟩,⟨0,10,(3,8),3,false,true⟩,⟨5,12,(3,9),2,true,true⟩,⟨12,15,(3,12),0,false,false⟩,⟨0,12,(3,14),3,false,false⟩,⟨5,12,(3,15),2,true,false⟩,⟨5,10,(4,6),1,true,true⟩,⟨5,12,(4,8),1,true,true⟩,⟨0,10,(4,9),4,false,true⟩,⟨0,12,(4,13),4,false,false⟩,⟨5,12,(4,16),1,true,false⟩,⟨5,12,(5,7),0,false,true⟩,⟨5,15,(5,10),0,false,true⟩,⟨5,12,(6,8),1,false,true⟩,⟨10,12,(6,11),4,true,true⟩,⟨10,15,(6,14),4,true,true⟩,⟨5,12,(7,9),2,false,true⟩,⟨5,15,(7,12),2,false,true⟩,⟨10,15,(7,13),3,true,true⟩,⟨12,15,(7,15),5,true,false⟩,⟨5,12,(8,10),3,false,true⟩,⟨10,15,(8,12),2,true,true⟩,⟨5,15,(8,13),3,false,true⟩,⟨12,15,(8,14),4,true,true⟩,⟨12,15,(8,16),4,true,false⟩,⟨10,15,(9,11),1,true,true⟩,⟨12,15,(9,13),3,true,true⟩,⟨5,15,(9,14),4,false,true⟩,⟨0,12,(9,15),2,true,true⟩,⟨5,12,(10,12),5,false,false⟩,⟨0,12,(10,14),3,true,true⟩,⟨5,15,(10,15),5,false,false⟩,⟨0,12,(11,13),4,true,true⟩,⟨10,12,(11,16),1,false,false⟩,⟨0,10,(12,14),3,true,false⟩,⟨0,10,(13,15),2,true,false⟩,⟨10,15,(14,16),4,false,false⟩],[
  ([(5,16),(3,11),(6,12)],[.inr ((5,16),(3,11),C8AdaptiveRow.word 0 16 5 4 3 11 10),.inr ((5,16),(6,12),C8AdaptiveRow.word 0 16 5 6 12 11 10),.inr ((3,11),(6,12),C8AdaptiveRow.word 10 11 3 4 5 6 12)]),
  ([(5,11),(7,16),(0,4)],[.inr ((5,11),(7,16),C8AdaptiveRow.word 0 16 7 6 5 11 10),.inr ((5,11),(0,4),C8AdaptiveRow.word 10 11 5 4 0 16 15),.inr ((7,16),(0,4),C8AdaptiveRow.word 0 4 5 6 7 16 15)]),
  ([(10,13),(7,11),(6,15),(0,11)],[.inr ((10,13),(7,11),C8AdaptiveRow.word 5 6 7 11 10 13 12),.inl ((10,13),(6,15),C8RimCover.word 6 7 8 9 10 13 14 15),.inr ((10,13),(0,11),C8AdaptiveRow.word 10 13 12 11 0 16 15),.inr ((7,11),(6,15),C8AdaptiveRow.word 0 16 15 6 7 11 10),.inr ((7,11),(0,11),C8AdaptiveRow.word 5 6 7 11 0 16 15),.inr ((6,15),(0,11),C8AdaptiveRow.word 5 6 15 16 0 11 10)]),
  ([(9,12),(12,15),(5,14),(6,9)],[.inr ((9,12),(12,15),C8AdaptiveRow.word 5 6 7 8 9 12 15),.inl ((9,12),(5,14),C8RimCover.word 5 6 7 8 9 12 13 14),.inr ((9,12),(6,9),C8AdaptiveRow.word 5 6 9 12 13 14 15),.inr ((12,15),(5,14),C8AdaptiveRow.word 0 16 15 12 13 14 5),.inr ((12,15),(6,9),C8AdaptiveRow.word 5 6 9 10 11 12 15),.inl ((5,14),(6,9),C8RimCover.word 5 6 9 10 11 12 13 14)]),
  ([(1,15),(3,16),(10,16),(4,12)],[.inr ((1,15),(3,16),C8AdaptiveRow.word 0 1 15 16 3 4 5),.inr ((1,15),(10,16),C8AdaptiveRow.word 0 1 15 16 10 11 12),.inl ((1,15),(4,12),C8RimCover.word 1 2 3 4 12 13 14 15),.inr ((3,16),(10,16),C8AdaptiveRow.word 5 4 3 16 10 11 12),.inr ((3,16),(4,12),C8AdaptiveRow.word 0 16 3 4 12 11 10),.inr ((10,16),(4,12),C8AdaptiveRow.word 0 16 10 11 12 4 5)]),
  ([(0,14),(5,13),(2,5)],[.inl ((0,14),(5,13),C8RimCover.word 0 1 2 3 4 5 13 14),.inr ((0,14),(2,5),C8AdaptiveRow.word 5 2 1 0 14 13 12),.inl ((5,13),(2,5),C8RimCover.word 13 14 15 16 0 1 2 5)]),
  ([(5,8),(6,10),(11,14),(8,11)],[.inr ((5,8),(6,10),C8AdaptiveRow.word 5 8 7 6 10 11 12),.inr ((5,8),(11,14),C8AdaptiveRow.word 5 8 9 10 11 14 15),.inr ((5,8),(8,11),C8AdaptiveRow.word 5 8 11 12 13 14 15),.inr ((6,10),(11,14),C8AdaptiveRow.word 5 6 10 11 14 13 12),.inr ((6,10),(8,11),C8AdaptiveRow.word 5 6 10 9 8 11 12),.inr ((11,14),(8,11),C8AdaptiveRow.word 5 6 7 8 11 14 15)]),
  ([(7,10),(4,7),(1,4)],[.inr ((7,10),(4,7),C8AdaptiveRow.word 0 1 2 3 4 7 10),.inr ((7,10),(1,4),C8AdaptiveRow.word 0 1 4 5 6 7 10),.inr ((4,7),(1,4),C8AdaptiveRow.word 0 1 4 7 8 9 10)]),
  ([(0,3),(4,15),(13,16)],[.inr ((0,3),(4,15),C8AdaptiveRow.word 0 3 4 15 14 13 12),.inr ((0,3),(13,16),C8AdaptiveRow.word 5 4 3 0 16 13 12),.inr ((4,15),(13,16),C8AdaptiveRow.word 0 16 13 14 15 4 5)]),
  ([(3,6),(4,10),(0,6)],[.inr ((3,6),(4,10),C8AdaptiveRow.word 5 6 3 4 10 11 12),.inr ((3,6),(0,6),C8AdaptiveRow.word 5 4 3 6 0 16 15),.inr ((4,10),(0,6),C8AdaptiveRow.word 0 6 5 4 10 11 12)]),
  ([(2,16),(11,15)],[.inr ((2,16),(11,15),C8AdaptiveRow.word 0 1 2 16 15 11 10)]),
  ([(12,16),(5,9),(1,5)],[.inr ((12,16),(5,9),C8AdaptiveRow.word 0 16 12 11 10 9 5),.inr ((12,16),(1,5),C8AdaptiveRow.word 5 1 0 16 12 11 10),.inr ((5,9),(1,5),C8AdaptiveRow.word 0 1 5 9 10 11 12)]),
]⟩
private theorem check68 : C8AdaptiveRimCover.Checked p68 cover68 43 := by
  constructor <;> decide +kernel

private def p69 : List (Fin 17) := [0,5,10,13,15]
private def cover69 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨5,15,(0,2),3,true,false⟩,⟨5,13,(0,4),1,true,false⟩,⟨0,10,(0,5),0,false,true⟩,⟨5,13,(0,6),1,false,false⟩,⟨5,15,(0,8),3,false,false⟩,⟨10,13,(0,9),1,true,false⟩,⟨10,13,(0,11),1,false,false⟩,⟨10,15,(0,13),3,false,false⟩,⟨5,15,(0,15),5,true,false⟩,⟨5,15,(1,3),2,true,false⟩,⟨5,13,(1,5),0,false,false⟩,⟨0,10,(1,6),1,false,true⟩,⟨5,15,(1,7),2,false,false⟩,⟨5,10,(1,9),4,true,true⟩,⟨10,13,(1,10),0,false,false⟩,⟨10,15,(1,12),2,false,false⟩,⟨5,15,(1,14),4,true,true⟩,⟨5,15,(1,16),4,true,false⟩,⟨5,15,(2,4),1,true,false⟩,⟨5,15,(2,6),1,false,false⟩,⟨0,10,(2,7),2,false,true⟩,⟨5,10,(2,8),3,true,true⟩,⟨0,13,(2,10),2,false,true⟩,⟨10,15,(2,11),1,false,false⟩,⟨5,15,(2,13),3,true,true⟩,⟨13,15,(2,14),1,false,false⟩,⟨5,13,(2,15),3,true,false⟩,⟨0,13,(2,16),2,false,false⟩,⟨5,15,(3,5),0,false,false⟩,⟨5,10,(3,7),2,true,true⟩,⟨0,10,(3,8),3,false,true⟩,⟨0,13,(3,11),3,false,true⟩,⟨5,15,(3,12),2,true,true⟩,⟨0,5,(3,14),3,true,true⟩,⟨0,13,(3,15),3,false,false⟩,⟨5,13,(3,16),2,true,false⟩,⟨5,10,(4,6),1,true,true⟩,⟨5,13,(4,9),1,true,true⟩,⟨0,13,(4,12),4,false,true⟩,⟨0,5,(4,13),4,true,true⟩,⟨0,15,(4,16),4,false,false⟩,⟨5,13,(5,8),0,false,true⟩,⟨5,15,(5,10),0,false,true⟩,⟨10,13,(5,13),5,true,false⟩,⟨5,13,(6,9),1,false,true⟩,⟨5,15,(6,11),1,false,true⟩,⟨10,13,(6,12),4,true,true⟩,⟨10,15,(6,14),4,true,true⟩,⟨5,13,(7,10),2,false,true⟩,⟨10,13,(7,11),3,true,true⟩,⟨5,15,(7,12),2,false,true⟩,⟨10,15,(7,13),3,true,true⟩,⟨10,13,(7,15),3,true,false⟩,⟨5,13,(7,16),2,false,false⟩,⟨5,13,(8,11),3,false,true⟩,⟨10,15,(8,12),2,true,true⟩,⟨5,15,(8,13),3,false,true⟩,⟨0,10,(8,14),3,true,true⟩,⟨10,13,(8,16),2,true,false⟩,⟨10,15,(9,11),1,true,true⟩,⟨5,13,(9,12),4,false,true⟩,⟨0,10,(9,13),4,true,true⟩,⟨13,15,(9,14),4,true,true⟩,⟨0,10,(10,12),5,true,false⟩,⟨5,13,(10,13),5,false,false⟩,⟨5,15,(10,15),5,false,false⟩,⟨0,10,(11,13),4,true,false⟩,⟨0,13,(11,14),3,true,true⟩,⟨0,15,(11,16),1,true,true⟩,⟨0,10,(12,14),3,true,false⟩,⟨10,13,(12,16),2,false,false⟩,⟨0,10,(13,15),2,true,false⟩,⟨10,15,(14,16),4,false,false⟩],[
  ([(1,13),(5,11)],[.inl ((1,13),(5,11),C8RimCover.word 1 2 3 4 5 11 12 13)]),
  ([(3,9),(0,12)],[.inl ((3,9),(0,12),C8RimCover.word 0 1 2 3 9 10 11 12)]),
  ([(8,10),(9,15)],[.inl ((8,10),(9,15),C8RimCover.word 8 9 15 14 13 12 11 10)]),
  ([(6,15),(12,15)],[.inl ((6,15),(12,15),C8RimCover.word 6 7 8 9 10 11 12 15)]),
  ([(1,4)],[]),
  ([(13,16)],[]),
  ([(6,8)],[]),
  ([(5,9)],[]),
  ([(4,10)],[]),
  ([(5,16)],[]),
  ([(2,5)],[]),
  ([(4,15)],[]),
  ([(10,14)],[]),
  ([(4,8)],[]),
  ([(5,7)],[]),
  ([(0,3)],[]),
  ([(4,7)],[]),
  ([(1,15)],[]),
  ([(10,16)],[]),
  ([(5,14)],[]),
  ([(7,9)],[]),
  ([(6,10)],[]),
  ([(0,14)],[]),
  ([(3,6)],[]),
  ([(11,15)],[]),
]⟩
private theorem check69 : C8AdaptiveRimCover.Checked p69 cover69 43 := by
  constructor <;> decide +kernel

private def p70 : List (Fin 17) := [0,7,9,12,14]
private def cover70 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨0,7,(0,2),0,false,true⟩,⟨0,9,(0,4),0,false,true⟩,⟨7,14,(0,5),2,true,false⟩,⟨9,12,(0,9),0,false,false⟩,⟨9,14,(0,11),2,false,false⟩,⟨0,7,(0,12),0,false,false⟩,⟨0,9,(0,14),0,false,false⟩,⟨0,7,(1,3),1,false,true⟩,⟨0,9,(1,5),1,false,true⟩,⟨7,14,(1,6),1,true,false⟩,⟨9,14,(1,10),1,false,false⟩,⟨12,14,(1,13),1,false,false⟩,⟨0,12,(1,16),1,false,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨0,9,(2,6),2,false,true⟩,⟨7,14,(2,7),0,false,false⟩,⟨0,7,(2,10),2,false,false⟩,⟨0,14,(2,11),2,false,true⟩,⟨7,14,(2,14),5,true,false⟩,⟨0,12,(2,15),2,false,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨0,9,(3,7),3,false,true⟩,⟨7,9,(3,8),4,true,true⟩,⟨0,7,(3,9),3,false,false⟩,⟨7,12,(3,11),4,true,true⟩,⟨0,14,(3,12),3,false,true⟩,⟨0,12,(3,14),3,false,false⟩,⟨7,14,(3,15),4,true,false⟩,⟨0,14,(3,16),3,false,false⟩,⟨0,7,(4,6),4,false,true⟩,⟨0,9,(4,8),4,false,true⟩,⟨7,12,(4,10),3,true,true⟩,⟨9,12,(4,12),5,true,false⟩,⟨0,14,(4,13),4,false,true⟩,⟨0,14,(4,15),4,false,false⟩,⟨7,14,(4,16),3,true,false⟩,⟨0,7,(5,7),5,false,false⟩,⟨7,12,(5,9),2,true,true⟩,⟨9,12,(5,11),4,true,true⟩,⟨9,14,(5,13),4,true,true⟩,⟨0,14,(5,14),5,false,false⟩,⟨0,9,(5,16),1,true,true⟩,⟨7,12,(6,8),1,true,true⟩,⟨9,12,(6,10),3,true,true⟩,⟨9,14,(6,12),3,true,true⟩,⟨9,12,(6,14),3,true,false⟩,⟨0,9,(6,15),2,true,true⟩,⟨7,14,(7,9),0,false,true⟩,⟨9,14,(7,11),2,true,true⟩,⟨0,7,(7,12),5,true,false⟩,⟨9,12,(7,15),2,true,false⟩,⟨9,14,(8,10),1,true,true⟩,⟨12,14,(8,13),4,true,true⟩,⟨9,12,(8,16),1,true,false⟩,⟨7,14,(9,11),2,false,true⟩,⟨0,9,(9,12),5,true,false⟩,⟨0,7,(9,14),3,true,false⟩,⟨7,12,(9,15),2,false,false⟩,⟨7,14,(10,12),3,false,true⟩,⟨0,9,(10,13),4,true,false⟩,⟨7,12,(10,14),3,false,false⟩,⟨0,7,(10,15),2,true,false⟩,⟨9,12,(10,16),1,false,false⟩,⟨7,14,(11,13),4,false,true⟩,⟨0,9,(11,14),3,true,false⟩,⟨9,12,(11,15),2,false,false⟩,⟨0,7,(11,16),1,true,false⟩,⟨7,14,(12,14),5,false,false⟩,⟨0,9,(12,15),2,true,false⟩,⟨9,14,(12,16),3,false,false⟩,⟨9,14,(13,15),4,false,false⟩,⟨0,9,(13,16),1,true,false⟩],[
  ([(1,7)],[]),
  ([(1,14)],[]),
  ([(1,4)],[]),
  ([(5,8)],[]),
  ([(0,15)],[]),
  ([(8,12)],[]),
  ([(9,13)],[]),
  ([(0,13)],[]),
  ([(6,9)],[]),
  ([(2,8)],[]),
  ([(0,3)],[]),
  ([(7,13)],[]),
  ([(14,16)],[]),
  ([(8,14)],[]),
  ([(2,16)],[]),
  ([(1,15),(1,9)],[.inl ((1,15),(1,9),C8RimCover.word 9 10 11 12 13 14 15 1)]),
  ([(2,5),(4,9)],[.inl ((2,5),(4,9),C8RimCover.word 2 3 4 9 8 7 6 5)]),
  ([(7,10),(7,16)],[.inl ((7,10),(7,16),C8RimCover.word 10 11 12 13 14 15 16 7)]),
  ([(8,11),(0,8)],[.inl ((8,11),(0,8),C8RimCover.word 11 12 13 14 15 16 0 8)]),
  ([(4,7),(6,11)],[.inl ((4,7),(6,11),C8RimCover.word 4 5 6 11 10 9 8 7)]),
  ([(0,6)],[]),
  ([(1,12),(5,10)],[.inl ((1,12),(5,10),C8RimCover.word 1 2 3 4 5 10 11 12)]),
  ([(2,13)],[]),
  ([(3,6)],[]),
]⟩
private theorem check70 : C8AdaptiveRimCover.Checked p70 cover70 43 := by
  constructor <;> decide +kernel

private def p71 : List (Fin 17) := [0,7,10,12,14]
private def cover71 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨0,7,(0,2),0,false,true⟩,⟨7,14,(0,5),2,true,false⟩,⟨10,14,(0,8),2,true,false⟩,⟨7,14,(0,9),2,false,false⟩,⟨10,14,(0,12),2,false,false⟩,⟨0,10,(0,15),0,false,false⟩,⟨0,7,(1,3),1,false,true⟩,⟨7,14,(1,6),1,true,false⟩,⟨10,14,(1,9),1,true,false⟩,⟨0,14,(1,10),1,false,true⟩,⟨12,14,(1,13),1,false,false⟩,⟨0,10,(1,14),1,false,false⟩,⟨0,12,(1,16),1,false,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨7,14,(2,7),0,false,false⟩,⟨10,14,(2,10),0,false,false⟩,⟨0,14,(2,11),2,false,true⟩,⟨0,10,(2,13),2,false,false⟩,⟨7,14,(2,14),5,true,false⟩,⟨0,12,(2,15),2,false,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨0,10,(3,8),3,false,true⟩,⟨7,10,(3,9),4,true,true⟩,⟨7,12,(3,11),4,true,true⟩,⟨0,14,(3,12),3,false,true⟩,⟨0,12,(3,14),3,false,false⟩,⟨7,14,(3,15),4,true,false⟩,⟨0,14,(3,16),3,false,false⟩,⟨0,7,(4,6),4,false,true⟩,⟨7,10,(4,8),3,true,true⟩,⟨0,10,(4,9),4,false,true⟩,⟨7,12,(4,10),3,true,true⟩,⟨7,14,(4,12),3,true,true⟩,⟨0,14,(4,13),4,false,true⟩,⟨0,14,(4,15),4,false,false⟩,⟨7,14,(4,16),3,true,false⟩,⟨0,7,(5,7),5,false,false⟩,⟨7,12,(5,9),2,true,true⟩,⟨0,10,(5,10),5,false,false⟩,⟨7,14,(5,11),2,true,true⟩,⟨7,10,(5,13),2,true,false⟩,⟨10,14,(5,14),5,true,false⟩,⟨7,12,(6,8),1,true,true⟩,⟨7,14,(6,10),1,true,true⟩,⟨10,12,(6,11),4,true,true⟩,⟨7,10,(6,14),1,true,false⟩,⟨10,14,(6,15),4,true,false⟩,⟨7,14,(7,9),0,false,true⟩,⟨10,14,(7,12),3,true,true⟩,⟨7,10,(7,15),0,false,false⟩,⟨10,14,(7,16),3,true,false⟩,⟨7,14,(8,10),1,false,true⟩,⟨10,14,(8,11),2,true,true⟩,⟨12,14,(8,13),4,true,true⟩,⟨7,10,(8,14),1,false,false⟩,⟨7,12,(8,16),1,false,false⟩,⟨7,14,(9,11),2,false,true⟩,⟨7,10,(9,13),2,false,false⟩,⟨0,7,(9,14),3,true,false⟩,⟨7,12,(9,15),2,false,false⟩,⟨7,14,(10,12),3,false,true⟩,⟨7,12,(10,14),3,false,false⟩,⟨0,7,(10,15),2,true,false⟩,⟨7,14,(10,16),3,false,false⟩,⟨7,14,(11,13),4,false,true⟩,⟨7,14,(11,15),4,false,false⟩,⟨10,12,(11,16),1,false,false⟩,⟨7,14,(12,14),5,false,false⟩,⟨0,10,(13,15),2,true,false⟩,⟨10,14,(13,16),3,false,false⟩,⟨0,10,(14,16),1,true,false⟩],[
  ([(11,14),(0,14),(8,12),(12,16),(7,10)],[.inr ((11,14),(0,14),C8AdaptiveRow.word 0 14 11 10 9 8 7),.inr ((11,14),(8,12),C8AdaptiveRow.word 7 8 12 13 14 11 10),.inr ((11,14),(12,16),C8AdaptiveRow.word 0 16 12 13 14 11 10),.inr ((11,14),(7,10),C8AdaptiveRow.word 0 16 15 14 11 10 7),.inr ((0,14),(8,12),C8AdaptiveRow.word 0 14 13 12 8 9 10),.inr ((0,14),(12,16),C8AdaptiveRow.word 0 14 15 16 12 11 10),.inr ((0,14),(7,10),C8AdaptiveRow.word 0 14 13 12 11 10 7),.inr ((8,12),(12,16),C8AdaptiveRow.word 10 9 8 12 16 15 14),.inr ((8,12),(7,10),C8AdaptiveRow.word 7 10 9 8 12 13 14),.inr ((12,16),(7,10),C8AdaptiveRow.word 7 10 11 12 16 15 14)]),
  ([(10,13),(6,12)],[.inr ((10,13),(6,12),C8AdaptiveRow.word 7 6 12 11 10 13 14)]),
  ([(12,15),(0,13)],[.inr ((12,15),(0,13),C8AdaptiveRow.word 0 13 14 15 12 11 10)]),
  ([(9,12),(7,11)],[.inr ((9,12),(7,11),C8AdaptiveRow.word 7 11 10 9 12 13 14)]),
  ([(1,7),(7,13)],[.inr ((1,7),(7,13),C8AdaptiveRow.word 0 1 7 13 12 11 10)]),
  ([(0,6),(1,12),(0,11)],[.inr ((0,6),(1,12),C8AdaptiveRow.word 7 6 0 1 12 11 10),.inr ((0,6),(0,11),C8AdaptiveRow.word 7 6 0 11 12 13 14),.inr ((1,12),(0,11),C8AdaptiveRow.word 10 11 0 1 12 13 14)]),
  ([(2,6),(1,4),(1,15),(4,7)],[.inr ((2,6),(1,4),C8AdaptiveRow.word 0 1 4 3 2 6 7),.inr ((2,6),(1,15),C8AdaptiveRow.word 0 16 15 1 2 6 7),.inr ((2,6),(4,7),C8AdaptiveRow.word 0 1 2 6 5 4 7),.inr ((1,4),(1,15),C8AdaptiveRow.word 7 6 5 4 1 15 14),.inr ((1,4),(4,7),C8AdaptiveRow.word 0 1 4 7 8 9 10),.inr ((1,15),(4,7),C8AdaptiveRow.word 7 4 3 2 1 15 14)]),
  ([(1,5),(3,6),(0,3),(6,9)],[.inr ((1,5),(3,6),C8AdaptiveRow.word 0 1 5 4 3 6 7),.inr ((1,5),(0,3),C8AdaptiveRow.word 0 3 2 1 5 6 7),.inr ((1,5),(6,9),C8AdaptiveRow.word 0 1 5 6 9 8 7),.inr ((3,6),(0,3),C8AdaptiveRow.word 0 3 6 7 8 9 10),.inr ((3,6),(6,9),C8AdaptiveRow.word 0 1 2 3 6 9 10),.inr ((0,3),(6,9),C8AdaptiveRow.word 0 3 4 5 6 9 10)]),
  ([(0,4),(2,5),(2,16),(2,8)],[.inr ((0,4),(2,5),C8AdaptiveRow.word 0 4 3 2 5 6 7),.inr ((0,4),(2,16),C8AdaptiveRow.word 0 4 3 2 16 15 14),.inl ((0,4),(2,8),C8RimCover.word 0 1 2 8 7 6 5 4),.inr ((2,5),(2,16),C8AdaptiveRow.word 7 6 5 2 16 15 14),.inr ((2,5),(2,8),C8AdaptiveRow.word 7 6 5 2 8 9 10),.inr ((2,16),(2,8),C8AdaptiveRow.word 10 9 8 2 16 15 14)]),
  ([(5,16),(3,7),(5,8)],[.inl ((5,16),(3,7),C8RimCover.word 5 6 7 3 2 1 0 16),.inr ((5,16),(5,8),C8AdaptiveRow.word 10 9 8 5 16 15 14),.inr ((3,7),(5,8),C8AdaptiveRow.word 7 3 4 5 8 9 10)]),
]⟩
private theorem check71 : C8AdaptiveRimCover.Checked p71 cover71 43 := by
  constructor <;> decide +kernel

private def p72 : List (Fin 17) := [0,7,10,12,15]
private def cover72 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨0,7,(0,2),0,false,true⟩,⟨7,15,(0,4),3,true,false⟩,⟨0,10,(0,5),0,false,true⟩,⟨12,15,(0,9),3,true,false⟩,⟨0,7,(0,12),0,false,false⟩,⟨10,15,(0,13),3,false,false⟩,⟨0,10,(0,15),0,false,false⟩,⟨0,7,(1,3),1,false,true⟩,⟨7,15,(1,5),2,true,false⟩,⟨0,10,(1,6),1,false,true⟩,⟨7,15,(1,9),2,false,false⟩,⟨12,15,(1,10),2,true,false⟩,⟨10,15,(1,12),2,false,false⟩,⟨12,15,(1,14),2,false,false⟩,⟨0,12,(1,16),1,false,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨7,15,(2,6),1,true,false⟩,⟨0,10,(2,7),2,false,true⟩,⟨7,15,(2,8),1,false,false⟩,⟨7,10,(2,10),5,true,false⟩,⟨12,15,(2,11),1,true,false⟩,⟨12,15,(2,13),1,false,false⟩,⟨7,15,(2,15),5,true,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨7,15,(3,7),0,false,false⟩,⟨0,10,(3,8),3,false,true⟩,⟨7,10,(3,9),4,true,true⟩,⟨7,12,(3,11),4,true,true⟩,⟨12,15,(3,12),0,false,false⟩,⟨7,15,(3,14),4,true,true⟩,⟨7,15,(3,16),4,true,false⟩,⟨0,7,(4,6),4,false,true⟩,⟨7,10,(4,8),3,true,true⟩,⟨0,10,(4,9),4,false,true⟩,⟨7,12,(4,10),3,true,true⟩,⟨7,10,(4,12),3,true,false⟩,⟨7,15,(4,13),3,true,true⟩,⟨0,7,(4,15),2,true,true⟩,⟨0,15,(4,16),4,false,false⟩,⟨0,7,(5,7),5,false,false⟩,⟨7,12,(5,9),2,true,true⟩,⟨0,10,(5,10),5,false,false⟩,⟨7,10,(5,13),2,true,false⟩,⟨0,7,(5,14),3,true,true⟩,⟨7,12,(6,8),1,true,true⟩,⟨10,12,(6,11),4,true,true⟩,⟨10,15,(6,14),4,true,true⟩,⟨7,15,(7,10),0,false,true⟩,⟨0,7,(7,12),5,true,false⟩,⟨10,15,(7,13),3,true,true⟩,⟨12,15,(7,15),5,true,false⟩,⟨7,15,(8,11),1,false,true⟩,⟨10,15,(8,12),2,true,true⟩,⟨0,7,(8,13),4,true,false⟩,⟨12,15,(8,14),4,true,true⟩,⟨12,15,(8,16),4,true,false⟩,⟨10,15,(9,11),1,true,true⟩,⟨7,15,(9,12),2,false,true⟩,⟨12,15,(9,13),3,true,true⟩,⟨0,7,(9,14),3,true,false⟩,⟨7,12,(9,15),2,false,false⟩,⟨0,10,(10,12),5,true,false⟩,⟨7,15,(10,13),3,false,true⟩,⟨7,12,(10,14),3,false,false⟩,⟨0,7,(10,15),2,true,false⟩,⟨7,12,(11,13),4,false,false⟩,⟨7,15,(11,14),4,false,true⟩,⟨10,12,(11,16),1,false,false⟩,⟨0,10,(12,14),3,true,false⟩,⟨7,15,(12,15),5,false,false⟩,⟨0,10,(13,15),2,true,false⟩,⟨10,15,(14,16),4,false,false⟩],[
  ([(1,13),(0,3)],[.inl ((1,13),(0,3),C8RimCover.word 1 2 3 0 16 15 14 13)]),
  ([(3,15),(5,11)],[.inl ((3,15),(5,11),C8RimCover.word 3 4 5 11 12 13 14 15)]),
  ([(2,14),(6,12)],[.inl ((2,14),(6,12),C8RimCover.word 2 3 4 5 6 12 13 14)]),
  ([(0,8),(0,14)],[.inl ((0,8),(0,14),C8RimCover.word 8 9 10 11 12 13 14 0)]),
  ([(6,9),(6,15)],[.inl ((6,9),(6,15),C8RimCover.word 9 10 11 12 13 14 15 6)]),
  ([(13,16),(7,16)],[.inl ((13,16),(7,16),C8RimCover.word 7 8 9 10 11 12 13 16)]),
  ([(1,4)],[]),
  ([(7,11)],[]),
  ([(2,16)],[]),
  ([(1,15)],[]),
  ([(6,10)],[]),
  ([(1,7)],[]),
  ([(12,16)],[]),
  ([(2,5)],[]),
  ([(5,8)],[]),
  ([(5,16)],[]),
  ([(11,15)],[]),
  ([(0,11)],[]),
  ([(10,16)],[]),
  ([(3,6)],[]),
  ([(7,9)],[]),
  ([(8,10)],[]),
  ([(0,6)],[]),
  ([(4,7)],[]),
]⟩
private theorem check72 : C8AdaptiveRimCover.Checked p72 cover72 43 := by
  constructor <;> decide +kernel

private def p73 : List (Fin 17) := [0,8,10,12,15]
private def cover73 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨0,8,(0,3),0,false,true⟩,⟨8,15,(0,5),3,true,false⟩,⟨8,12,(0,8),0,false,false⟩,⟨12,15,(0,9),3,true,false⟩,⟨8,15,(0,11),3,false,false⟩,⟨10,15,(0,13),3,false,false⟩,⟨0,10,(0,15),0,false,false⟩,⟨0,8,(1,4),1,false,true⟩,⟨8,15,(1,6),2,true,false⟩,⟨12,15,(1,10),2,true,false⟩,⟨10,15,(1,12),2,false,false⟩,⟨12,15,(1,14),2,false,false⟩,⟨0,12,(1,16),1,false,false⟩,⟨0,8,(2,5),2,false,true⟩,⟨8,15,(2,7),1,true,false⟩,⟨12,15,(2,11),1,true,false⟩,⟨12,15,(2,13),1,false,false⟩,⟨0,12,(2,15),2,false,false⟩,⟨0,8,(3,6),3,false,true⟩,⟨8,15,(3,8),0,false,false⟩,⟨12,15,(3,12),0,false,false⟩,⟨0,12,(3,14),3,false,false⟩,⟨8,15,(3,15),5,true,false⟩,⟨0,8,(4,7),4,false,true⟩,⟨8,10,(4,9),4,true,true⟩,⟨8,12,(4,13),4,true,false⟩,⟨8,15,(4,16),4,true,false⟩,⟨0,8,(5,8),5,false,false⟩,⟨8,12,(5,10),3,true,true⟩,⟨8,15,(5,13),3,true,true⟩,⟨8,12,(5,14),3,true,false⟩,⟨8,12,(6,9),2,true,true⟩,⟨10,12,(6,11),4,true,true⟩,⟨8,15,(6,12),2,true,true⟩,⟨10,15,(6,14),4,true,true⟩,⟨8,12,(6,15),2,true,false⟩,⟨8,15,(7,11),1,true,true⟩,⟨10,15,(7,13),3,true,true⟩,⟨12,15,(7,15),5,true,false⟩,⟨8,12,(7,16),1,true,false⟩,⟨8,15,(8,10),0,false,true⟩,⟨10,15,(8,12),2,true,true⟩,⟨12,15,(8,14),4,true,true⟩,⟨12,15,(8,16),4,true,false⟩,⟨10,15,(9,11),1,true,true⟩,⟨12,15,(9,13),3,true,true⟩,⟨8,10,(9,14),1,false,false⟩,⟨0,12,(9,15),2,true,true⟩,⟨8,15,(10,12),2,false,true⟩,⟨0,12,(10,14),3,true,true⟩,⟨8,12,(10,15),2,false,false⟩,⟨8,15,(11,13),3,false,true⟩,⟨8,12,(11,14),3,false,false⟩,⟨0,8,(11,15),2,true,false⟩,⟨10,12,(11,16),1,false,false⟩,⟨8,15,(12,14),4,false,true⟩,⟨8,15,(12,16),4,false,false⟩,⟨8,15,(13,15),5,false,false⟩,⟨10,15,(14,16),4,false,false⟩],[
  ([(10,16)],[]),
  ([(8,11)],[]),
  ([(7,10)],[]),
  ([(0,2),(1,7)],[.inl ((0,2),(1,7),C8RimCover.word 0 1 7 6 5 4 3 2)]),
  ([(3,16),(2,6)],[.inl ((3,16),(2,6),C8RimCover.word 3 4 5 6 2 1 0 16)]),
  ([(5,9)],[]),
  ([(9,12),(1,9)],[.inl ((9,12),(1,9),C8RimCover.word 12 13 14 15 16 0 1 9)]),
  ([(1,3),(2,8)],[.inl ((1,3),(2,8),C8RimCover.word 1 2 8 7 6 5 4 3)]),
  ([(0,4),(3,7)],[.inl ((0,4),(3,7),C8RimCover.word 0 1 2 3 7 6 5 4)]),
  ([(6,10)],[]),
  ([(2,4),(2,10)],[.inl ((2,4),(2,10),C8RimCover.word 4 5 6 7 8 9 10 2)]),
  ([(10,13),(0,12)],[.inl ((10,13),(0,12),C8RimCover.word 10 11 12 0 16 15 14 13)]),
  ([(7,9),(3,11)],[.inl ((7,9),(3,11),C8RimCover.word 3 4 5 6 7 9 10 11)]),
  ([(2,16),(4,12)],[.inl ((2,16),(4,12),C8RimCover.word 2 3 4 12 13 14 15 16)]),
  ([(6,8)],[]),
  ([(1,15)],[]),
  ([(13,16)],[]),
  ([(0,14)],[]),
  ([(5,7),(0,6)],[.inl ((5,7),(0,6),C8RimCover.word 0 1 2 3 4 5 7 6)]),
  ([(4,8),(1,5)],[.inl ((4,8),(1,5),C8RimCover.word 1 2 3 4 8 7 6 5)]),
  ([(3,5),(4,10)],[.inl ((3,5),(4,10),C8RimCover.word 3 4 10 9 8 7 6 5)]),
  ([(4,15),(8,13)],[.inl ((4,15),(8,13),C8RimCover.word 4 5 6 7 8 13 14 15)]),
  ([(12,15),(2,14)],[.inl ((12,15),(2,14),C8RimCover.word 12 13 14 2 1 0 16 15)]),
  ([(7,12),(5,16)],[.inl ((7,12),(5,16),C8RimCover.word 5 6 7 12 13 14 15 16)]),
  ([(3,9),(1,13)],[.inl ((3,9),(1,13),C8RimCover.word 1 2 3 9 10 11 12 13)]),
  ([(5,11),(4,6)],[.inl ((5,11),(4,6),C8RimCover.word 4 5 11 10 9 8 7 6)]),
]⟩
private theorem check73 : C8AdaptiveRimCover.Checked p73 cover73 43 := by
  constructor <;> decide +kernel

private def p74 : List (Fin 17) := [0,8,10,13,15]
private def cover74 : C8AdaptiveRimCover.Plan 17 := ⟨[⟨0,8,(0,3),0,false,true⟩,⟨8,15,(0,5),3,true,false⟩,⟨0,13,(0,8),0,false,true⟩,⟨10,13,(0,9),1,true,false⟩,⟨10,13,(0,11),1,false,false⟩,⟨10,15,(0,13),3,false,false⟩,⟨0,10,(0,15),0,false,false⟩,⟨0,8,(1,4),1,false,true⟩,⟨8,15,(1,6),2,true,false⟩,⟨0,13,(1,9),1,false,true⟩,⟨10,13,(1,10),0,false,false⟩,⟨10,15,(1,12),2,false,false⟩,⟨0,10,(1,14),1,false,false⟩,⟨0,8,(2,5),2,false,true⟩,⟨8,15,(2,7),1,true,false⟩,⟨0,13,(2,10),2,false,true⟩,⟨10,15,(2,11),1,false,false⟩,⟨0,10,(2,13),2,false,false⟩,⟨13,15,(2,14),1,false,false⟩,⟨0,13,(2,16),2,false,false⟩,⟨0,8,(3,6),3,false,true⟩,⟨8,15,(3,8),0,false,false⟩,⟨0,13,(3,11),3,false,true⟩,⟨0,10,(3,12),3,false,false⟩,⟨8,15,(3,15),5,true,false⟩,⟨0,8,(4,7),4,false,true⟩,⟨8,10,(4,9),4,true,true⟩,⟨8,13,(4,12),4,true,true⟩,⟨8,15,(4,16),4,true,false⟩,⟨0,8,(5,8),5,false,false⟩,⟨0,10,(5,10),5,false,false⟩,⟨8,13,(5,11),3,true,true⟩,⟨10,13,(5,13),5,true,false⟩,⟨8,13,(6,10),2,true,true⟩,⟨10,13,(6,12),4,true,true⟩,⟨10,15,(6,14),4,true,true⟩,⟨8,13,(7,9),1,true,true⟩,⟨10,13,(7,11),3,true,true⟩,⟨10,15,(7,13),3,true,true⟩,⟨10,13,(7,15),3,true,false⟩,⟨8,15,(8,10),0,false,true⟩,⟨10,15,(8,12),2,true,true⟩,⟨0,10,(8,14),3,true,true⟩,⟨10,13,(8,16),2,true,false⟩,⟨10,15,(9,11),1,true,true⟩,⟨0,10,(9,13),4,true,true⟩,⟨13,15,(9,14),4,true,true⟩,⟨8,15,(10,12),2,false,true⟩,⟨0,8,(10,14),3,true,false⟩,⟨0,13,(10,15),2,true,true⟩,⟨8,13,(10,16),2,false,false⟩,⟨8,15,(11,13),3,false,true⟩,⟨0,13,(11,14),3,true,true⟩,⟨8,13,(11,15),3,false,false⟩,⟨0,15,(11,16),1,true,true⟩,⟨8,15,(12,14),4,false,true⟩,⟨10,13,(12,16),2,false,false⟩,⟨8,15,(13,15),5,false,false⟩,⟨10,15,(14,16),4,false,false⟩],[
  ([(1,15)],[]),
  ([(9,15)],[]),
  ([(0,14)],[]),
  ([(13,16),(7,16)],[.inl ((13,16),(7,16),C8RimCover.word 7 8 9 10 11 12 13 16)]),
  ([(5,7),(0,6)],[.inl ((5,7),(0,6),C8RimCover.word 0 1 2 3 4 5 7 6)]),
  ([(2,15),(1,5)],[.inl ((2,15),(1,5),C8RimCover.word 2 3 4 5 1 0 16 15)]),
  ([(4,8)],[]),
  ([(6,8),(1,7)],[.inl ((6,8),(1,7),C8RimCover.word 1 2 3 4 5 6 8 7)]),
  ([(5,9),(2,6)],[.inl ((5,9),(2,6),C8RimCover.word 2 3 4 5 9 8 7 6)]),
  ([(3,16)],[]),
  ([(4,6),(5,16)],[.inl ((4,6),(5,16),C8RimCover.word 5 6 4 3 2 1 0 16)]),
  ([(0,4),(3,7)],[.inl ((0,4),(3,7),C8RimCover.word 0 1 2 3 7 6 5 4)]),
  ([(12,15),(6,15)],[.inl ((12,15),(6,15),C8RimCover.word 6 7 8 9 10 11 12 15)]),
  ([(8,11),(5,14)],[.inl ((8,11),(5,14),C8RimCover.word 5 6 7 8 11 12 13 14)]),
  ([(1,16),(4,13)],[.inl ((1,16),(4,13),C8RimCover.word 1 2 3 4 13 14 15 16)]),
  ([(9,12)],[]),
  ([(0,2)],[]),
  ([(7,10)],[]),
  ([(6,9),(8,13)],[.inl ((6,9),(8,13),C8RimCover.word 6 7 8 13 12 11 10 9)]),
  ([(1,3),(2,8)],[.inl ((1,3),(2,8),C8RimCover.word 1 2 8 7 6 5 4 3)]),
  ([(10,13),(0,12)],[.inl ((10,13),(0,12),C8RimCover.word 10 11 12 0 16 15 14 13)]),
  ([(6,11),(4,15)],[.inl ((6,11),(4,15),C8RimCover.word 4 5 6 11 12 13 14 15)]),
  ([(7,12),(3,14)],[.inl ((7,12),(3,14),C8RimCover.word 3 4 5 6 7 12 13 14)]),
  ([(3,5),(4,10)],[.inl ((3,5),(4,10),C8RimCover.word 3 4 10 9 8 7 6 5)]),
  ([(2,4),(3,9)],[.inl ((2,4),(3,9),C8RimCover.word 2 3 9 8 7 6 5 4)]),
  ([(1,13)],[]),
]⟩
private theorem check74 : C8AdaptiveRimCover.Checked p74 cover74 43 := by
  constructor <;> decide +kernel

private def cells : List (Cell sharedRows17 43) := [
  .unique ⟨p0,cover0,check0⟩,
  .unique ⟨p1,cover1,check1⟩,
  .unique ⟨p2,cover2,check2⟩,
  .shared ⟨[0,2,4,9,12],[⟨4,12,(0,13),4,true,false⟩,⟨4,12,(3,16),1,true,false⟩,⟨0,9,(0,14),0,false,false⟩,⟨2,9,(10,15),4,true,false⟩,⟨2,9,(1,5),1,true,true⟩,⟨4,12,(2,15),2,true,false⟩,⟨4,12,(1,14),3,true,false⟩,⟨4,12,(0,4),0,false,false⟩,⟨0,4,(1,15),2,true,true⟩,⟨2,9,(11,16),3,true,false⟩,⟨2,12,(1,16),1,true,false⟩,⟨4,12,(0,11),4,true,true⟩,⟨2,9,(2,4),0,false,true⟩,⟨0,12,(3,14),3,false,false⟩,⟨4,9,(2,6),2,true,true⟩,⟨0,9,(5,9),5,false,false⟩,⟨0,9,(3,7),3,false,true⟩,⟨9,12,(6,10),3,true,true⟩,⟨2,9,(5,7),3,false,true⟩,⟨2,9,(0,6),2,true,true⟩,⟨4,12,(5,8),1,false,true⟩,⟨0,2,(1,6),1,false,false⟩,⟨2,9,(6,8),4,false,true⟩,⟨0,9,(3,11),3,false,false⟩,⟨4,12,(6,9),2,false,true⟩,⟨2,12,(2,7),0,false,true⟩,⟨4,9,(7,11),3,false,false⟩,⟨0,9,(4,8),4,false,true⟩,⟨4,12,(8,11),4,false,true⟩,⟨2,12,(4,9),2,false,true⟩,⟨0,12,(11,13),4,true,true⟩,⟨4,9,(6,12),2,false,false⟩,⟨0,9,(11,14),3,true,false⟩,⟨2,12,(7,12),5,false,false⟩],by constructor <;> decide +kernel⟩,
  .unique ⟨p4,cover4,check4⟩,
  .unique ⟨p5,cover5,check5⟩,
  .unique ⟨p6,cover6,check6⟩,
  .unique ⟨p7,cover7,check7⟩,
  .unique ⟨p8,cover8,check8⟩,
  .unique ⟨p9,cover9,check9⟩,
  .unique ⟨p10,cover10,check10⟩,
  .shared ⟨[0,2,5,9,12],[⟨0,9,(0,14),0,false,false⟩,⟨2,9,(10,15),4,true,false⟩,⟨2,9,(1,5),1,true,true⟩,⟨0,12,(2,15),2,false,false⟩,⟨2,9,(2,4),0,false,true⟩,⟨0,12,(3,14),3,false,false⟩,⟨0,9,(2,6),2,false,true⟩,⟨0,9,(5,9),5,false,false⟩,⟨5,9,(3,6),2,true,true⟩,⟨5,12,(4,16),1,true,false⟩,⟨0,9,(3,7),3,false,true⟩,⟨9,12,(6,10),3,true,true⟩,⟨5,12,(5,7),0,false,true⟩,⟨2,9,(0,6),2,true,true⟩,⟨5,12,(6,8),1,false,true⟩,⟨0,9,(3,11),3,false,false⟩,⟨5,12,(8,10),3,false,true⟩,⟨5,12,(3,9),2,true,true⟩,⟨5,9,(8,11),3,false,false⟩,⟨2,12,(4,9),2,false,true⟩,⟨5,12,(10,12),5,false,false⟩,⟨9,12,(5,11),4,true,true⟩,⟨0,9,(11,14),3,true,false⟩,⟨5,9,(7,12),2,false,false⟩,⟨0,9,(12,15),2,true,false⟩,⟨0,9,(8,13),4,true,true⟩,⟨2,12,(0,15),2,true,false⟩,⟨9,12,(10,16),1,false,false⟩,⟨5,9,(3,12),2,true,false⟩,⟨2,9,(3,5),1,false,true⟩,⟨2,12,(4,15),2,false,false⟩,⟨2,5,(0,8),2,true,false⟩,⟨2,9,(4,6),2,false,true⟩,⟨0,9,(5,16),1,true,true⟩,⟨2,5,(1,9),1,true,false⟩,⟨5,12,(7,9),2,false,true⟩,⟨0,5,(2,8),2,false,false⟩,⟨9,12,(4,12),5,true,false⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,2,5,9,14],[⟨5,14,(0,3),2,true,false⟩,⟨5,14,(1,13),4,true,true⟩,⟨5,14,(0,14),5,true,false⟩,⟨2,9,(10,15),4,true,false⟩,⟨2,9,(1,5),1,true,true⟩,⟨0,5,(2,15),2,true,true⟩,⟨5,14,(1,15),4,true,false⟩,⟨2,9,(11,16),3,true,false⟩,⟨0,5,(1,16),1,true,true⟩,⟨9,14,(0,11),2,false,false⟩,⟨2,9,(2,4),0,false,true⟩,⟨0,5,(3,14),3,true,true⟩,⟨0,9,(2,6),2,false,true⟩,⟨5,14,(5,9),0,false,true⟩,⟨0,9,(3,7),3,false,true⟩,⟨5,14,(6,10),1,false,true⟩,⟨2,9,(5,7),3,false,true⟩,⟨2,9,(0,6),2,true,true⟩,⟨2,9,(6,8),4,false,true⟩,⟨5,14,(3,11),2,true,true⟩,⟨9,14,(7,11),2,true,true⟩,⟨2,5,(4,8),2,false,false⟩,⟨9,14,(8,10),1,true,true⟩,⟨2,5,(3,9),1,false,false⟩,⟨5,14,(9,13),4,false,true⟩,⟨9,14,(12,16),3,false,false⟩,⟨0,9,(11,14),3,true,false⟩,⟨5,9,(7,12),2,false,false⟩,⟨0,14,(11,15),2,true,true⟩,⟨5,14,(8,12),3,false,true⟩,⟨0,9,(12,15),2,true,false⟩,⟨0,9,(8,13),4,true,true⟩,⟨5,14,(2,16),3,true,false⟩,⟨2,9,(0,12),2,true,false⟩,⟨9,14,(5,13),4,true,true⟩],by constructor <;> decide +kernel⟩,
  .unique ⟨p13,cover13,check13⟩,
  .shared ⟨[0,2,5,10,14],[⟨5,14,(0,3),2,true,false⟩,⟨5,14,(1,13),4,true,true⟩,⟨2,10,(0,13),2,true,false⟩,⟨2,5,(3,16),3,true,true⟩,⟨2,14,(1,3),1,false,false⟩,⟨0,10,(2,13),2,false,false⟩,⟨2,10,(1,14),1,true,false⟩,⟨2,14,(0,4),2,false,false⟩,⟨0,5,(1,16),1,true,true⟩,⟨2,14,(0,11),2,true,true⟩,⟨5,10,(3,7),2,true,true⟩,⟨5,14,(6,10),1,false,true⟩,⟨2,10,(4,7),2,false,true⟩,⟨0,10,(0,5),0,false,true⟩,⟨2,10,(5,8),3,false,true⟩,⟨5,14,(1,6),1,false,false⟩,⟨2,10,(6,9),4,false,true⟩,⟨0,10,(2,7),2,false,true⟩,⟨5,14,(7,11),2,false,true⟩,⟨2,5,(4,8),2,false,false⟩,⟨10,14,(8,11),2,true,true⟩,⟨0,10,(4,9),4,false,true⟩,⟨5,14,(9,13),4,false,true⟩,⟨2,14,(12,16),3,true,true⟩,⟨2,10,(11,15),4,true,false⟩,⟨5,14,(8,12),3,false,true⟩,⟨0,10,(0,15),0,false,false⟩,⟨0,14,(10,16),1,true,true⟩,⟨0,14,(3,12),3,false,true⟩,⟨5,10,(4,6),1,true,true⟩,⟨2,14,(5,16),3,false,false⟩,⟨10,14,(1,9),1,true,false⟩,⟨2,10,(7,10),5,false,false⟩,⟨0,10,(3,8),3,false,true⟩,⟨2,10,(4,13),2,false,false⟩,⟨5,10,(9,11),4,false,false⟩,⟨5,14,(4,10),1,true,true⟩,⟨5,10,(6,14),1,false,false⟩],by constructor <;> decide +kernel⟩,
  .unique ⟨p15,cover15,check15⟩,
  .unique ⟨p16,cover16,check16⟩,
  .unique ⟨p17,cover17,check17⟩,
  .unique ⟨p18,cover18,check18⟩,
  .unique ⟨p19,cover19,check19⟩,
  .unique ⟨p20,cover20,check20⟩,
  .shared ⟨[0,2,7,10,14],[⟨2,10,(0,13),2,true,false⟩,⟨0,14,(3,16),3,false,false⟩,⟨2,14,(1,3),1,false,false⟩,⟨0,10,(2,13),2,false,false⟩,⟨2,10,(1,14),1,true,false⟩,⟨2,14,(0,4),2,false,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨2,10,(3,14),1,false,false⟩,⟨2,10,(3,6),1,false,true⟩,⟨7,14,(4,16),3,true,false⟩,⟨2,10,(4,7),2,false,true⟩,⟨7,14,(0,5),2,true,false⟩,⟨2,10,(5,8),3,false,true⟩,⟨7,14,(1,6),1,true,false⟩,⟨2,7,(6,8),4,false,false⟩,⟨7,10,(3,11),4,true,false⟩,⟨2,10,(6,9),4,false,true⟩,⟨7,14,(2,7),0,false,false⟩,⟨7,14,(8,10),1,false,true⟩,⟨7,10,(3,9),4,true,true⟩,⟨10,14,(8,11),2,true,true⟩,⟨0,10,(4,9),4,false,true⟩,⟨7,10,(9,13),2,false,false⟩,⟨2,14,(12,16),3,true,true⟩,⟨7,14,(10,12),3,false,true⟩,⟨7,14,(5,11),2,true,true⟩,⟨0,10,(0,15),0,false,false⟩,⟨7,14,(10,16),3,false,false⟩,⟨0,14,(3,12),3,false,true⟩,⟨2,10,(2,5),0,false,true⟩,⟨7,14,(3,15),4,true,false⟩,⟨2,10,(8,16),3,true,true⟩,⟨0,7,(3,5),3,false,true⟩,⟨0,14,(4,15),4,false,false⟩,⟨10,14,(0,8),2,true,false⟩,⟨0,7,(4,6),4,false,true⟩,⟨2,14,(5,16),3,false,false⟩,⟨10,14,(1,9),1,true,false⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,2,7,10,15],[⟨10,15,(0,13),3,false,false⟩,⟨7,15,(3,16),4,true,false⟩,⟨2,7,(1,3),1,true,true⟩,⟨0,10,(2,13),2,false,false⟩,⟨7,15,(1,5),2,true,false⟩,⟨7,15,(2,15),5,true,false⟩,⟨2,10,(1,14),1,true,false⟩,⟨7,15,(0,4),3,true,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨7,15,(3,14),4,true,true⟩,⟨7,15,(2,6),1,true,false⟩,⟨2,7,(5,9),3,false,false⟩,⟨2,10,(3,6),1,false,true⟩,⟨0,15,(4,16),4,false,false⟩,⟨2,10,(4,7),2,false,true⟩,⟨2,15,(0,5),3,false,false⟩,⟨2,10,(5,8),3,false,true⟩,⟨2,10,(1,6),1,true,true⟩,⟨2,7,(6,8),4,false,false⟩,⟨7,10,(3,11),4,true,false⟩,⟨2,10,(6,9),4,false,true⟩,⟨0,10,(2,7),2,false,true⟩,⟨7,15,(8,11),1,false,true⟩,⟨0,10,(4,9),4,false,true⟩,⟨7,10,(9,13),2,false,false⟩,⟨2,10,(12,16),3,true,false⟩,⟨2,10,(10,14),5,true,false⟩,⟨10,15,(1,12),2,false,false⟩,⟨7,15,(11,14),4,false,true⟩,⟨0,7,(7,12),5,true,false⟩,⟨2,10,(11,15),4,true,false⟩,⟨10,15,(8,12),2,true,true⟩,⟨7,15,(12,15),5,false,false⟩,⟨0,7,(8,13),4,true,false⟩],by constructor <;> decide +kernel⟩,
  .unique ⟨p23,cover23,check23⟩,
  .unique ⟨p24,cover24,check24⟩,
  .unique ⟨p25,cover25,check25⟩,
  .unique ⟨p26,cover26,check26⟩,
  .unique ⟨p27,cover27,check27⟩,
  .unique ⟨p28,cover28,check28⟩,
  .unique ⟨p29,cover29,check29⟩,
  .unique ⟨p30,cover30,check30⟩,
  .unique ⟨p31,cover31,check31⟩,
  .shared ⟨[0,3,5,8,12],[⟨3,12,(0,3),0,false,false⟩,⟨5,12,(1,13),4,true,false⟩,⟨3,12,(0,14),3,true,false⟩,⟨8,12,(10,15),2,false,false⟩,⟨3,8,(1,5),2,true,true⟩,⟨0,12,(2,15),2,false,false⟩,⟨3,12,(1,15),2,true,false⟩,⟨3,12,(11,16),4,true,true⟩,⟨3,8,(2,4),1,true,true⟩,⟨0,12,(3,14),3,false,false⟩,⟨5,8,(2,6),3,true,true⟩,⟨3,12,(5,9),2,false,true⟩,⟨0,8,(3,6),3,false,true⟩,⟨5,12,(4,16),1,true,false⟩,⟨3,12,(3,7),0,false,true⟩,⟨3,12,(6,10),3,false,true⟩,⟨0,8,(4,7),4,false,true⟩,⟨5,12,(0,5),0,false,false⟩,⟨5,12,(5,7),0,false,true⟩,⟨3,8,(0,6),3,true,true⟩,⟨5,12,(6,8),1,false,true⟩,⟨5,8,(3,11),2,true,false⟩,⟨5,8,(7,11),2,false,false⟩,⟨5,12,(4,8),1,true,true⟩,⟨5,12,(8,10),3,false,true⟩,⟨5,12,(3,9),2,true,true⟩,⟨5,12,(9,13),4,false,false⟩,⟨0,8,(12,16),1,true,false⟩,⟨5,12,(10,12),5,false,false⟩,⟨3,8,(5,11),2,false,false⟩,⟨0,12,(10,14),3,true,true⟩,⟨0,8,(1,12),1,false,false⟩,⟨0,12,(11,13),4,true,true⟩,⟨5,8,(6,12),1,false,false⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,3,5,8,13],[⟨5,13,(0,13),5,true,false⟩,⟨5,13,(3,16),2,true,false⟩,⟨3,13,(1,3),0,false,false⟩,⟨0,3,(2,13),4,true,true⟩,⟨5,13,(1,5),0,false,false⟩,⟨5,13,(2,15),3,true,false⟩,⟨5,13,(1,14),4,true,false⟩,⟨5,13,(0,4),1,true,false⟩,⟨3,13,(1,16),2,true,false⟩,⟨3,13,(0,11),3,true,true⟩,⟨3,8,(2,4),1,true,true⟩,⟨0,5,(3,14),3,true,true⟩,⟨0,8,(3,6),3,false,true⟩,⟨3,5,(4,16),4,true,true⟩,⟨0,5,(3,7),3,false,false⟩,⟨8,13,(6,10),2,true,true⟩,⟨5,13,(8,11),3,false,true⟩,⟨5,13,(4,9),1,true,true⟩,⟨0,8,(9,13),4,true,false⟩,⟨3,13,(12,16),4,true,true⟩,⟨0,8,(10,14),3,true,false⟩,⟨5,13,(1,12),4,true,true⟩,⟨0,13,(11,14),3,true,true⟩,⟨3,13,(7,12),4,false,true⟩,⟨8,13,(11,15),3,false,false⟩,⟨0,8,(8,12),5,true,false⟩,⟨3,13,(0,2),1,true,false⟩,⟨5,8,(1,7),4,true,true⟩,⟨0,3,(5,14),3,true,false⟩,⟨3,13,(0,15),3,true,false⟩,⟨8,13,(10,16),2,false,false⟩,⟨0,3,(3,12),5,true,false⟩,⟨0,5,(4,6),4,false,false⟩,⟨3,13,(5,16),2,false,false⟩,⟨5,8,(1,9),4,true,false⟩,⟨8,13,(7,9),1,true,true⟩,⟨0,5,(2,8),2,false,false⟩,⟨8,13,(4,12),4,true,true⟩],by constructor <;> decide +kernel⟩,
  .unique ⟨p34,cover34,check34⟩,
  .unique ⟨p35,cover35,check35⟩,
  .shared ⟨[0,3,5,10,13],[⟨5,13,(0,13),5,true,false⟩,⟨5,13,(3,16),2,true,false⟩,⟨3,13,(1,3),0,false,false⟩,⟨0,10,(2,13),2,false,false⟩,⟨5,13,(1,5),0,false,false⟩,⟨5,13,(2,15),3,true,false⟩,⟨5,13,(1,14),4,true,false⟩,⟨5,13,(0,4),1,true,false⟩,⟨3,13,(1,16),2,true,false⟩,⟨10,13,(0,11),1,false,false⟩,⟨3,10,(5,7),2,false,true⟩,⟨5,13,(0,6),1,false,false⟩,⟨5,13,(5,8),0,false,true⟩,⟨0,10,(1,6),1,false,true⟩,⟨3,10,(6,8),3,false,true⟩,⟨0,13,(3,11),3,false,true⟩,⟨5,13,(6,9),1,false,true⟩,⟨0,10,(2,7),2,false,true⟩,⟨5,13,(8,11),3,false,true⟩,⟨5,13,(4,9),1,true,true⟩,⟨0,10,(9,13),4,true,true⟩,⟨10,13,(12,16),2,false,false⟩,⟨0,10,(11,13),4,true,false⟩,⟨10,13,(6,12),4,true,true⟩,⟨0,13,(11,14),3,true,true⟩,⟨3,13,(7,12),4,false,true⟩,⟨3,13,(0,2),1,true,false⟩,⟨3,10,(1,7),2,true,true⟩,⟨0,3,(5,14),3,true,false⟩,⟨0,13,(2,16),2,false,false⟩,⟨3,10,(0,12),3,true,false⟩,⟨10,13,(5,13),5,true,false⟩,⟨5,10,(4,6),1,true,true⟩,⟨3,13,(5,16),2,false,false⟩,⟨5,10,(1,9),4,true,true⟩,⟨3,10,(7,9),4,false,true⟩,⟨5,10,(2,8),3,true,true⟩,⟨0,13,(4,12),4,false,true⟩],by constructor <;> decide +kernel⟩,
  .unique ⟨p37,cover37,check37⟩,
  .unique ⟨p38,cover38,check38⟩,
  .unique ⟨p39,cover39,check39⟩,
  .shared ⟨[0,3,7,10,12],[⟨3,12,(0,3),0,false,false⟩,⟨3,10,(1,13),2,true,false⟩,⟨3,12,(0,14),3,true,false⟩,⟨3,10,(10,15),5,true,false⟩,⟨0,7,(1,3),1,false,true⟩,⟨0,10,(2,13),2,false,false⟩,⟨3,12,(1,15),2,true,false⟩,⟨10,12,(11,16),1,false,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨0,12,(3,14),3,false,false⟩,⟨3,10,(2,6),1,true,true⟩,⟨7,12,(5,9),2,true,true⟩,⟨3,12,(3,7),0,false,true⟩,⟨3,12,(6,10),3,false,true⟩,⟨7,12,(6,8),1,true,true⟩,⟨7,12,(3,11),4,true,true⟩,⟨3,7,(6,9),3,false,false⟩,⟨0,10,(2,7),2,false,true⟩,⟨3,12,(7,11),4,false,true⟩,⟨7,10,(4,8),3,true,true⟩,⟨3,10,(8,10),5,false,false⟩,⟨7,10,(3,9),4,true,true⟩,⟨7,12,(11,13),4,false,false⟩,⟨3,10,(6,12),3,false,false⟩,⟨3,12,(12,15),5,true,false⟩,⟨0,7,(8,13),4,true,false⟩,⟨0,7,(0,2),0,false,true⟩,⟨3,10,(1,7),2,true,true⟩,⟨0,7,(5,14),3,true,true⟩,⟨3,7,(1,4),2,true,true⟩,⟨3,10,(2,14),1,true,false⟩,⟨7,10,(7,15),0,false,false⟩,⟨3,12,(2,16),1,true,false⟩,⟨3,10,(0,12),3,true,false⟩,⟨7,10,(5,13),2,true,false⟩,⟨3,10,(3,5),0,false,true⟩,⟨0,7,(4,15),2,true,true⟩,⟨3,10,(0,8),3,true,true⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,3,7,10,15],[⟨10,15,(0,13),3,false,false⟩,⟨7,15,(3,16),4,true,false⟩,⟨0,7,(1,3),1,false,true⟩,⟨0,10,(2,13),2,false,false⟩,⟨7,15,(1,5),2,true,false⟩,⟨7,15,(2,15),5,true,false⟩,⟨0,10,(1,14),1,false,false⟩,⟨7,15,(0,4),3,true,false⟩,⟨3,15,(2,4),1,false,false⟩,⟨7,15,(3,14),4,true,true⟩,⟨3,10,(5,7),2,false,true⟩,⟨3,15,(0,6),3,false,false⟩,⟨3,10,(6,8),3,false,true⟩,⟨7,10,(3,11),4,true,false⟩,⟨3,7,(6,9),3,false,false⟩,⟨0,10,(2,7),2,false,true⟩,⟨3,10,(7,11),4,false,false⟩,⟨7,10,(4,8),3,true,true⟩,⟨3,10,(8,10),5,false,false⟩,⟨7,10,(3,9),4,true,true⟩,⟨7,15,(8,11),1,false,true⟩,⟨0,10,(4,9),4,false,true⟩,⟨0,10,(11,13),4,true,false⟩,⟨3,10,(6,12),3,false,false⟩,⟨7,15,(11,14),4,false,true⟩,⟨0,7,(7,12),5,true,false⟩,⟨7,15,(12,15),5,false,false⟩,⟨0,7,(8,13),4,true,false⟩,⟨0,7,(0,2),0,false,true⟩,⟨3,10,(1,7),2,true,true⟩,⟨0,7,(5,14),3,true,true⟩,⟨3,7,(1,4),2,true,true⟩,⟨3,10,(2,14),1,true,false⟩,⟨7,10,(7,15),0,false,false⟩,⟨3,10,(3,5),0,false,true⟩,⟨0,7,(4,15),2,true,true⟩,⟨3,10,(0,8),3,true,true⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,3,7,12,15],[⟨3,15,(0,13),3,true,true⟩,⟨7,15,(3,16),4,true,false⟩,⟨3,12,(0,14),3,true,false⟩,⟨0,7,(10,15),2,true,false⟩,⟨0,7,(1,3),1,false,true⟩,⟨12,15,(2,13),1,false,false⟩,⟨7,15,(1,5),2,true,false⟩,⟨7,15,(2,15),5,true,false⟩,⟨12,15,(1,14),2,false,false⟩,⟨7,15,(0,4),3,true,false⟩,⟨3,12,(1,15),2,true,false⟩,⟨7,15,(11,16),4,false,false⟩,⟨3,15,(2,4),1,false,false⟩,⟨7,15,(3,14),4,true,true⟩,⟨7,15,(2,6),1,true,false⟩,⟨7,12,(5,9),2,true,true⟩,⟨7,15,(3,7),0,false,false⟩,⟨3,12,(6,10),3,false,true⟩,⟨0,7,(5,7),5,false,false⟩,⟨3,15,(0,6),3,false,false⟩,⟨7,12,(6,8),1,true,true⟩,⟨7,12,(3,11),4,true,true⟩,⟨3,12,(7,11),4,false,true⟩,⟨3,12,(4,8),1,false,true⟩,⟨7,12,(10,14),3,false,false⟩,⟨3,15,(1,12),2,true,true⟩,⟨7,15,(11,14),4,false,true⟩,⟨0,7,(7,12),5,true,false⟩,⟨7,15,(12,15),5,false,false⟩,⟨0,7,(8,13),4,true,false⟩,⟨0,7,(0,2),0,false,true⟩,⟨0,3,(1,7),1,false,false⟩,⟨0,7,(5,14),3,true,true⟩,⟨0,7,(3,5),3,false,true⟩,⟨0,7,(4,15),2,true,true⟩,⟨0,3,(0,8),0,false,false⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,3,8,10,12],[⟨3,12,(0,3),0,false,false⟩,⟨3,10,(1,13),2,true,false⟩,⟨3,12,(0,14),3,true,false⟩,⟨8,12,(10,15),2,false,false⟩,⟨3,8,(1,5),2,true,true⟩,⟨0,12,(2,15),2,false,false⟩,⟨3,12,(1,15),2,true,false⟩,⟨10,12,(11,16),1,false,false⟩,⟨3,8,(2,4),1,true,true⟩,⟨0,12,(3,14),3,false,false⟩,⟨3,10,(2,6),1,true,true⟩,⟨3,12,(5,9),2,false,true⟩,⟨0,8,(3,6),3,false,true⟩,⟨3,12,(4,16),1,false,false⟩,⟨3,12,(3,7),0,false,true⟩,⟨3,12,(6,10),3,false,true⟩,⟨0,8,(4,7),4,false,true⟩,⟨0,10,(0,5),0,false,true⟩,⟨3,10,(5,7),2,false,true⟩,⟨3,8,(0,6),3,true,true⟩,⟨0,8,(5,8),5,false,false⟩,⟨0,10,(1,6),1,false,true⟩,⟨8,12,(6,9),2,true,true⟩,⟨0,10,(2,7),2,false,true⟩,⟨3,12,(7,11),4,false,true⟩,⟨3,12,(4,8),1,false,true⟩,⟨0,10,(9,13),4,true,true⟩,⟨0,8,(12,16),1,true,false⟩,⟨0,10,(10,12),5,true,false⟩,⟨3,8,(5,11),2,false,false⟩,⟨0,12,(10,14),3,true,true⟩,⟨0,8,(1,12),1,false,false⟩,⟨0,12,(11,13),4,true,true⟩,⟨3,10,(6,12),3,false,false⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,3,8,10,13],[⟨0,8,(0,3),0,false,true⟩,⟨3,10,(1,13),2,true,false⟩,⟨3,13,(1,3),0,false,false⟩,⟨0,10,(2,13),2,false,false⟩,⟨0,10,(1,14),1,false,false⟩,⟨3,13,(0,4),1,false,false⟩,⟨3,13,(1,16),2,true,false⟩,⟨10,13,(0,11),1,false,false⟩,⟨0,8,(3,6),3,false,true⟩,⟨0,8,(4,16),1,true,true⟩,⟨0,8,(4,7),4,false,true⟩,⟨0,10,(0,5),0,false,true⟩,⟨3,10,(5,7),2,false,true⟩,⟨3,8,(0,6),3,true,true⟩,⟨0,8,(5,8),5,false,false⟩,⟨0,10,(1,6),1,false,true⟩,⟨3,10,(6,8),3,false,true⟩,⟨0,13,(3,11),3,false,true⟩,⟨0,10,(9,13),4,true,true⟩,⟨10,13,(12,16),2,false,false⟩,⟨0,10,(10,12),5,true,false⟩,⟨8,13,(5,11),3,true,true⟩,⟨0,8,(10,14),3,true,false⟩,⟨0,8,(1,12),1,false,false⟩,⟨0,10,(11,13),4,true,false⟩,⟨10,13,(6,12),4,true,true⟩,⟨0,13,(11,14),3,true,true⟩,⟨3,13,(7,12),4,false,true⟩,⟨8,13,(11,15),3,false,false⟩,⟨0,8,(8,12),5,true,false⟩,⟨3,13,(0,2),1,true,false⟩,⟨3,10,(1,7),2,true,true⟩,⟨0,3,(5,14),3,true,false⟩,⟨3,13,(0,15),3,true,false⟩,⟨8,13,(10,16),2,false,false⟩,⟨0,10,(3,12),3,false,false⟩],by constructor <;> decide +kernel⟩,
  .unique ⟨p45,cover45,check45⟩,
  .shared ⟨[0,3,8,12,15],[⟨3,12,(0,14),3,true,false⟩,⟨8,12,(10,15),2,false,false⟩,⟨3,15,(1,5),2,false,false⟩,⟨0,12,(2,15),2,false,false⟩,⟨3,12,(1,15),2,true,false⟩,⟨3,12,(11,16),4,true,true⟩,⟨0,12,(1,16),1,false,false⟩,⟨8,15,(0,11),3,false,false⟩,⟨3,15,(2,4),1,false,false⟩,⟨0,12,(3,14),3,false,false⟩,⟨0,3,(2,6),2,false,false⟩,⟨3,12,(5,9),2,false,true⟩,⟨0,8,(3,6),3,false,true⟩,⟨8,15,(4,16),4,true,false⟩,⟨3,12,(3,7),0,false,true⟩,⟨3,12,(6,10),3,false,true⟩,⟨0,8,(4,7),4,false,true⟩,⟨8,15,(0,5),3,true,false⟩,⟨0,8,(5,8),5,false,false⟩,⟨8,15,(1,6),2,true,false⟩,⟨8,12,(6,9),2,true,true⟩,⟨8,15,(2,7),1,true,false⟩,⟨8,15,(7,11),1,true,true⟩,⟨3,12,(4,8),1,false,true⟩,⟨12,15,(9,13),3,true,true⟩,⟨8,15,(12,16),4,false,false⟩,⟨8,15,(10,12),2,false,true⟩,⟨3,8,(5,11),2,false,false⟩,⟨0,12,(10,14),3,true,true⟩,⟨3,15,(1,12),2,true,true⟩,⟨8,15,(11,13),3,false,true⟩,⟨8,15,(6,12),2,true,true⟩,⟨0,8,(11,15),2,true,false⟩,⟨3,12,(8,12),5,false,false⟩],by constructor <;> decide +kernel⟩,
  .unique ⟨p47,cover47,check47⟩,
  .unique ⟨p48,cover48,check48⟩,
  .unique ⟨p49,cover49,check49⟩,
  .shared ⟨[0,4,7,9,12],[⟨4,12,(0,13),4,true,false⟩,⟨4,12,(3,16),1,true,false⟩,⟨0,9,(0,14),0,false,false⟩,⟨0,7,(10,15),2,true,false⟩,⟨4,7,(1,5),3,true,true⟩,⟨4,12,(2,15),2,true,false⟩,⟨4,12,(1,14),3,true,false⟩,⟨4,12,(0,4),0,false,false⟩,⟨0,4,(1,15),2,true,true⟩,⟨0,7,(11,16),1,true,false⟩,⟨0,12,(1,16),1,false,false⟩,⟨4,12,(0,11),4,true,true⟩,⟨0,7,(2,4),2,false,true⟩,⟨0,12,(3,14),3,false,false⟩,⟨4,9,(2,6),2,true,true⟩,⟨7,12,(5,9),2,true,true⟩,⟨0,9,(3,7),3,false,true⟩,⟨9,12,(6,10),3,true,true⟩,⟨0,7,(5,7),5,false,false⟩,⟨4,7,(0,6),4,true,true⟩,⟨7,12,(6,8),1,true,true⟩,⟨7,12,(3,11),4,true,true⟩,⟨4,12,(6,9),2,false,true⟩,⟨0,4,(2,7),2,false,false⟩,⟨4,9,(7,11),3,false,false⟩,⟨0,9,(4,8),4,false,true⟩,⟨4,9,(8,10),4,false,false⟩,⟨0,7,(3,9),3,false,false⟩,⟨7,12,(11,13),4,false,false⟩,⟨4,9,(6,12),2,false,false⟩,⟨0,9,(11,14),3,true,false⟩,⟨0,7,(7,12),5,true,false⟩,⟨0,9,(12,15),2,true,false⟩,⟨7,9,(8,13),1,false,false⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,4,7,9,14],[⟨4,14,(0,13),4,true,true⟩,⟨0,14,(3,16),3,false,false⟩,⟨0,9,(0,14),0,false,false⟩,⟨0,7,(10,15),2,true,false⟩,⟨0,4,(1,15),2,true,true⟩,⟨0,7,(11,16),1,true,false⟩,⟨4,14,(1,16),3,true,false⟩,⟨9,14,(0,11),2,false,false⟩,⟨4,9,(2,6),2,true,true⟩,⟨0,9,(5,9),5,false,false⟩,⟨0,4,(3,6),3,false,false⟩,⟨7,14,(4,16),3,true,false⟩,⟨0,9,(3,7),3,false,true⟩,⟨7,14,(6,10),1,true,true⟩,⟨0,7,(5,7),5,false,false⟩,⟨4,14,(0,6),2,false,false⟩,⟨9,14,(7,11),2,true,true⟩,⟨0,9,(4,8),4,false,true⟩,⟨9,14,(8,10),1,true,true⟩,⟨0,7,(3,9),3,false,false⟩,⟨7,14,(10,12),3,false,true⟩,⟨7,14,(5,11),2,true,true⟩,⟨7,14,(11,13),4,false,true⟩,⟨9,14,(6,12),3,true,true⟩,⟨0,9,(11,14),3,true,false⟩,⟨4,14,(7,12),3,false,true⟩,⟨0,9,(12,15),2,true,false⟩,⟨7,9,(8,13),1,false,false⟩,⟨4,14,(0,2),2,true,false⟩,⟨4,9,(1,7),3,true,true⟩,⟨0,14,(5,14),5,false,false⟩,⟨4,14,(0,15),4,true,false⟩,⟨7,14,(10,16),3,false,false⟩,⟨0,14,(3,12),3,false,true⟩,⟨4,9,(3,5),1,true,true⟩,⟨0,14,(4,15),4,false,false⟩,⟨4,9,(0,8),4,true,true⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,4,7,12,14],[⟨4,14,(0,13),4,true,true⟩,⟨4,12,(3,16),1,true,false⟩,⟨4,14,(1,5),1,false,false⟩,⟨4,12,(2,15),2,true,false⟩,⟨4,12,(1,14),3,true,false⟩,⟨4,12,(0,4),0,false,false⟩,⟨0,4,(1,15),2,true,true⟩,⟨0,7,(11,16),1,true,false⟩,⟨4,14,(1,16),3,true,false⟩,⟨4,12,(0,11),4,true,true⟩,⟨4,14,(2,4),0,false,false⟩,⟨0,12,(3,14),3,false,false⟩,⟨0,4,(3,6),3,false,false⟩,⟨7,14,(4,16),3,true,false⟩,⟨4,12,(4,7),0,false,true⟩,⟨7,14,(0,5),2,true,false⟩,⟨0,7,(5,7),5,false,false⟩,⟨4,14,(0,6),2,false,false⟩,⟨4,12,(5,8),1,false,true⟩,⟨7,14,(1,6),1,true,false⟩,⟨7,12,(6,8),1,true,true⟩,⟨7,12,(3,11),4,true,true⟩,⟨4,12,(6,9),2,false,true⟩,⟨7,14,(2,7),0,false,false⟩,⟨7,14,(8,10),1,false,true⟩,⟨0,7,(3,9),3,false,false⟩,⟨4,12,(8,11),4,false,true⟩,⟨4,14,(4,9),0,false,true⟩,⟨7,14,(10,12),3,false,true⟩,⟨7,14,(5,11),2,true,true⟩,⟨7,12,(10,14),3,false,false⟩,⟨4,14,(1,12),3,true,true⟩,⟨4,14,(0,15),4,true,false⟩,⟨7,14,(10,16),3,false,false⟩,⟨0,14,(3,12),3,false,true⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,4,9,12,14],[⟨4,14,(0,13),4,true,true⟩,⟨4,12,(3,16),1,true,false⟩,⟨4,14,(1,5),1,false,false⟩,⟨4,12,(2,15),2,true,false⟩,⟨4,12,(1,14),3,true,false⟩,⟨4,12,(0,4),0,false,false⟩,⟨4,14,(1,16),3,true,false⟩,⟨9,14,(0,11),2,false,false⟩,⟨4,14,(2,4),0,false,false⟩,⟨0,12,(3,14),3,false,false⟩,⟨4,9,(2,6),2,true,true⟩,⟨0,9,(5,9),5,false,false⟩,⟨0,9,(3,7),3,false,true⟩,⟨9,12,(6,10),3,true,true⟩,⟨4,12,(6,9),2,false,true⟩,⟨0,4,(2,7),2,false,false⟩,⟨9,14,(7,11),2,true,true⟩,⟨0,9,(4,8),4,false,true⟩,⟨4,12,(8,11),4,false,true⟩,⟨4,14,(4,9),0,false,true⟩,⟨0,12,(10,14),3,true,true⟩,⟨4,14,(1,12),3,true,true⟩,⟨0,12,(11,13),4,true,true⟩,⟨9,14,(6,12),3,true,true⟩,⟨0,9,(11,14),3,true,false⟩,⟨4,14,(7,12),3,false,true⟩,⟨0,9,(12,15),2,true,false⟩,⟨12,14,(8,13),4,true,true⟩,⟨4,14,(0,2),2,true,false⟩,⟨4,9,(1,7),3,true,true⟩,⟨0,14,(5,14),5,false,false⟩,⟨4,14,(0,15),4,true,false⟩,⟨9,12,(10,16),1,false,false⟩,⟨0,14,(3,12),3,false,true⟩,⟨4,9,(3,5),1,true,true⟩,⟨0,14,(4,15),4,false,false⟩,⟨4,9,(0,8),4,true,true⟩],by constructor <;> decide +kernel⟩,
  .unique ⟨p54,cover54,check54⟩,
  .shared ⟨[0,5,7,9,14],[⟨5,14,(0,3),2,true,false⟩,⟨5,14,(1,13),4,true,true⟩,⟨5,14,(0,14),5,true,false⟩,⟨0,7,(10,15),2,true,false⟩,⟨0,9,(1,5),1,false,true⟩,⟨0,5,(2,15),2,true,true⟩,⟨5,14,(1,15),4,true,false⟩,⟨0,7,(11,16),1,true,false⟩,⟨0,5,(1,16),1,true,true⟩,⟨9,14,(0,11),2,false,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨0,5,(3,14),3,true,true⟩,⟨0,9,(2,6),2,false,true⟩,⟨5,14,(5,9),0,false,true⟩,⟨5,9,(3,6),2,true,true⟩,⟨7,14,(4,16),3,true,false⟩,⟨0,9,(3,7),3,false,true⟩,⟨7,14,(6,10),1,true,true⟩,⟨9,14,(7,11),2,true,true⟩,⟨0,9,(4,8),4,false,true⟩,⟨9,14,(8,10),1,true,true⟩,⟨0,7,(3,9),3,false,false⟩,⟨5,14,(9,13),4,false,true⟩,⟨9,14,(12,16),3,false,false⟩,⟨7,14,(10,12),3,false,true⟩,⟨7,14,(5,11),2,true,true⟩,⟨7,14,(11,13),4,false,true⟩,⟨9,14,(6,12),3,true,true⟩,⟨0,9,(11,14),3,true,false⟩,⟨5,9,(7,12),2,false,false⟩,⟨7,14,(11,15),4,false,false⟩,⟨5,14,(8,12),3,false,true⟩,⟨0,9,(12,15),2,true,false⟩,⟨7,9,(8,13),1,false,false⟩],by constructor <;> decide +kernel⟩,
  .unique ⟨p56,cover56,check56⟩,
  .shared ⟨[0,5,7,10,14],[⟨5,14,(0,3),2,true,false⟩,⟨5,14,(1,13),4,true,true⟩,⟨5,14,(0,14),5,true,false⟩,⟨0,7,(10,15),2,true,false⟩,⟨0,7,(1,3),1,false,true⟩,⟨0,10,(2,13),2,false,false⟩,⟨5,14,(1,15),4,true,false⟩,⟨0,7,(11,16),1,true,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨0,5,(3,14),3,true,true⟩,⟨5,10,(3,7),2,true,true⟩,⟨7,14,(6,10),1,true,true⟩,⟨5,14,(7,11),2,false,true⟩,⟨7,10,(4,8),3,true,true⟩,⟨7,14,(8,10),1,false,true⟩,⟨7,10,(3,9),4,true,true⟩,⟨10,14,(8,11),2,true,true⟩,⟨0,10,(4,9),4,false,true⟩,⟨7,14,(10,12),3,false,true⟩,⟨7,14,(5,11),2,true,true⟩,⟨7,14,(11,15),4,false,false⟩,⟨5,14,(8,12),3,false,true⟩,⟨0,10,(0,15),0,false,false⟩,⟨7,14,(10,16),3,false,false⟩,⟨0,14,(3,12),3,false,true⟩,⟨5,14,(1,4),1,true,false⟩,⟨7,14,(2,14),5,true,false⟩,⟨7,10,(7,15),0,false,false⟩,⟨5,14,(2,5),0,false,false⟩,⟨7,14,(3,15),4,true,false⟩,⟨5,14,(8,16),3,false,false⟩,⟨5,14,(2,16),3,true,false⟩,⟨10,14,(0,12),2,false,false⟩,⟨7,10,(5,13),2,true,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨0,14,(4,15),4,false,false⟩,⟨10,14,(0,8),2,true,false⟩,⟨7,14,(7,9),0,false,true⟩,⟨5,10,(2,8),3,true,true⟩,⟨7,14,(4,12),3,true,true⟩],by constructor <;> decide +kernel⟩,
  .unique ⟨p58,cover58,check58⟩,
  .unique ⟨p59,cover59,check59⟩,
  .unique ⟨p60,cover60,check60⟩,
  .unique ⟨p61,cover61,check61⟩,
  .shared ⟨[0,5,8,10,13],[⟨5,13,(0,13),5,true,false⟩,⟨5,13,(3,16),2,true,false⟩,⟨5,13,(1,5),0,false,false⟩,⟨5,13,(2,15),3,true,false⟩,⟨5,13,(1,14),4,true,false⟩,⟨5,13,(0,4),1,true,false⟩,⟨0,5,(1,16),1,true,true⟩,⟨10,13,(0,11),1,false,false⟩,⟨0,8,(3,6),3,false,true⟩,⟨0,8,(4,16),1,true,true⟩,⟨5,10,(3,7),2,true,true⟩,⟨8,13,(6,10),2,true,true⟩,⟨0,8,(4,7),4,false,true⟩,⟨0,10,(0,5),0,false,true⟩,⟨5,13,(5,8),0,false,true⟩,⟨0,10,(1,6),1,false,true⟩,⟨5,13,(6,9),1,false,true⟩,⟨0,10,(2,7),2,false,true⟩,⟨5,13,(8,11),3,false,true⟩,⟨8,10,(4,9),4,true,true⟩,⟨0,10,(9,13),4,true,true⟩,⟨10,13,(12,16),2,false,false⟩,⟨0,10,(10,12),5,true,false⟩,⟨8,13,(5,11),3,true,true⟩,⟨0,8,(10,14),3,true,false⟩,⟨5,13,(1,12),4,true,true⟩,⟨0,10,(11,13),4,true,false⟩,⟨10,13,(6,12),4,true,true⟩,⟨8,13,(11,15),3,false,false⟩,⟨5,10,(8,12),3,false,false⟩,⟨0,10,(0,15),0,false,false⟩,⟨8,13,(10,16),2,false,false⟩,⟨0,10,(3,12),3,false,false⟩,⟨0,8,(2,5),2,false,true⟩,⟨0,13,(3,15),3,false,false⟩,⟨10,13,(8,16),2,true,false⟩],by constructor <;> decide +kernel⟩,
  .unique ⟨p63,cover63,check63⟩,
  .shared ⟨[0,5,8,12,15],[⟨0,8,(0,3),0,false,true⟩,⟨5,12,(1,13),4,true,false⟩,⟨5,15,(1,3),2,true,false⟩,⟨12,15,(2,13),1,false,false⟩,⟨5,15,(1,16),4,true,false⟩,⟨8,15,(0,11),3,false,false⟩,⟨5,15,(2,4),1,true,false⟩,⟨0,12,(3,14),3,false,false⟩,⟨0,8,(3,6),3,false,true⟩,⟨8,15,(4,16),4,true,false⟩,⟨0,8,(4,7),4,false,true⟩,⟨8,15,(0,5),3,true,false⟩,⟨0,8,(5,8),5,false,false⟩,⟨8,15,(1,6),2,true,false⟩,⟨5,12,(6,8),1,false,true⟩,⟨5,8,(3,11),2,true,false⟩,⟨8,12,(6,9),2,true,true⟩,⟨8,15,(2,7),1,true,false⟩,⟨8,15,(7,11),1,true,true⟩,⟨5,12,(4,8),1,true,true⟩,⟨8,15,(8,10),0,false,true⟩,⟨5,12,(3,9),2,true,true⟩,⟨12,15,(9,13),3,true,true⟩,⟨8,15,(12,16),4,false,false⟩,⟨0,12,(10,14),3,true,true⟩,⟨0,8,(1,12),1,false,false⟩,⟨8,15,(11,13),3,false,true⟩,⟨8,15,(6,12),2,true,true⟩,⟨8,12,(11,14),3,false,false⟩,⟨5,15,(7,12),2,false,true⟩,⟨0,8,(11,15),2,true,false⟩,⟨0,8,(8,12),5,true,false⟩,⟨5,15,(0,2),3,true,false⟩,⟨5,15,(1,7),2,false,false⟩,⟨8,12,(5,14),3,true,false⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,5,8,13,15],[⟨5,13,(0,13),5,true,false⟩,⟨5,13,(3,16),2,true,false⟩,⟨5,15,(1,3),2,true,false⟩,⟨5,15,(2,13),3,true,true⟩,⟨5,13,(1,5),0,false,false⟩,⟨5,13,(2,15),3,true,false⟩,⟨5,15,(1,14),4,true,true⟩,⟨5,13,(0,4),1,true,false⟩,⟨5,15,(1,16),4,true,false⟩,⟨8,15,(0,11),3,false,false⟩,⟨5,15,(2,4),1,true,false⟩,⟨0,5,(3,14),3,true,true⟩,⟨0,8,(3,6),3,false,true⟩,⟨8,15,(4,16),4,true,false⟩,⟨0,5,(3,7),3,false,false⟩,⟨8,13,(6,10),2,true,true⟩,⟨0,8,(4,7),4,false,true⟩,⟨8,15,(0,5),3,true,false⟩,⟨5,13,(5,8),0,false,true⟩,⟨8,15,(1,6),2,true,false⟩,⟨5,13,(6,9),1,false,true⟩,⟨8,15,(2,7),1,true,false⟩,⟨5,13,(8,11),3,false,true⟩,⟨5,13,(4,9),1,true,true⟩,⟨0,8,(9,13),4,true,false⟩,⟨8,15,(12,16),4,false,false⟩,⟨8,15,(10,12),2,false,true⟩,⟨8,13,(5,11),3,true,true⟩,⟨0,8,(10,14),3,true,false⟩,⟨5,13,(1,12),4,true,true⟩,⟨8,15,(11,13),3,false,true⟩,⟨8,15,(6,12),2,true,true⟩,⟨0,13,(11,14),3,true,true⟩,⟨5,15,(7,12),2,false,true⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,5,9,12,14],[⟨5,14,(0,3),2,true,false⟩,⟨12,14,(1,13),1,false,false⟩,⟨0,9,(1,5),1,false,true⟩,⟨0,12,(2,15),2,false,false⟩,⟨0,12,(1,16),1,false,false⟩,⟨9,14,(0,11),2,false,false⟩,⟨0,9,(2,6),2,false,true⟩,⟨5,14,(5,9),0,false,true⟩,⟨5,9,(3,6),2,true,true⟩,⟨5,12,(4,16),1,true,false⟩,⟨0,9,(3,7),3,false,true⟩,⟨9,12,(6,10),3,true,true⟩,⟨5,12,(6,8),1,false,true⟩,⟨5,14,(3,11),2,true,true⟩,⟨9,14,(7,11),2,true,true⟩,⟨5,12,(4,8),1,true,true⟩,⟨9,14,(8,10),1,true,true⟩,⟨5,12,(3,9),2,true,true⟩,⟨5,14,(9,13),4,false,true⟩,⟨9,14,(12,16),3,false,false⟩,⟨5,12,(10,12),5,false,false⟩,⟨9,12,(5,11),4,true,true⟩,⟨0,12,(11,13),4,true,true⟩,⟨9,14,(6,12),3,true,true⟩,⟨0,9,(11,14),3,true,false⟩,⟨5,9,(7,12),2,false,false⟩,⟨9,12,(11,15),2,false,false⟩,⟨5,14,(8,12),3,false,true⟩,⟨0,9,(12,15),2,true,false⟩,⟨12,14,(8,13),4,true,true⟩,⟨5,14,(1,4),1,true,false⟩,⟨5,12,(2,14),3,true,false⟩,⟨9,12,(7,15),2,true,false⟩,⟨5,14,(2,5),0,false,false⟩,⟨5,12,(3,15),2,true,false⟩,⟨9,12,(8,16),1,true,false⟩],by constructor <;> decide +kernel⟩,
  .unique ⟨p67,cover67,check67⟩,
  .unique ⟨p68,cover68,check68⟩,
  .unique ⟨p69,cover69,check69⟩,
  .unique ⟨p70,cover70,check70⟩,
  .unique ⟨p71,cover71,check71⟩,
  .unique ⟨p72,cover72,check72⟩,
  .unique ⟨p73,cover73,check73⟩,
  .unique ⟨p74,cover74,check74⟩,
]
private theorem allProfiles : C8FastRimProfiles.normalized 17 5=cells.map profile := by decide +kernel

theorem bound17At5 {n : Nat} (G : Graph n) (f : Fin 17 → Fin n) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast 18) (avoid : ¬ContainsExact G 8) (x : Fin n)
    (away : ∀ i,x≠f i) (hits : 5≤G.neighbourCountOn f x) : (G.induced f).edgeCount≤43 :=
  actual G f (by decide) once rim longest avoid x away (by decide) hits
    sharedRows17 sharedCheck17 cells (allProfiles ▸ List.Subset.refl _)

#print axioms bound17At5
end Erdos556External.C8MixedRimCover
