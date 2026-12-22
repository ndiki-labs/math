module
import all C8MixedRimCover
import all C8SharedRim14

/-! Christian Hissibini, private. Checked attachment certificate schedule. -/
namespace Erdos556External.C8MixedRimCover
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def p0 : List (Fin 14) := [0,2,4]
private def cover0 : C8AdaptiveRimCover.Plan 14 := ⟨[⟨0,4,(0,9),0,false,false⟩,⟨0,2,(1,6),1,false,false⟩,⟨0,2,(1,10),4,true,true⟩,⟨0,4,(1,12),2,true,true⟩,⟨0,4,(2,7),2,false,false⟩,⟨0,4,(2,11),3,true,true⟩,⟨0,4,(3,6),3,false,false⟩,⟨2,4,(3,8),1,false,false⟩,⟨2,4,(3,12),4,true,true⟩,⟨0,4,(4,9),5,true,false⟩,⟨0,4,(5,10),4,true,false⟩,⟨0,4,(6,11),3,true,false⟩,⟨0,4,(7,12),2,true,false⟩,⟨0,4,(8,13),1,true,false⟩],[
  ([(0,3)],[]),
  ([(1,4)],[]),
  ([(2,5),(4,7)],[.inr ((2,5),(4,7),C8AdaptiveRow.word 0 1 2 5 6 7 4)]),
  ([(2,13),(0,11)],[.inr ((2,13),(0,11),C8AdaptiveRow.word 0 11 12 13 2 3 4)]),
  ([(7,10),(10,13),(0,5)],[.inr ((7,10),(10,13),C8AdaptiveRow.word 0 13 10 7 6 5 4),.inl ((7,10),(0,5),C8RimCover.word 5 6 7 10 11 12 13 0),.inl ((10,13),(0,5),C8RimCover.word 5 6 7 8 9 10 13 0)]),
  ([(8,11),(4,13),(5,8)],[.inl ((8,11),(4,13),C8RimCover.word 4 5 6 7 8 11 12 13),.inr ((8,11),(5,8),C8AdaptiveRow.word 0 13 12 11 8 5 4),.inl ((4,13),(5,8),C8RimCover.word 4 5 8 9 10 11 12 13)]),
  ([(6,9),(9,12)],[.inr ((6,9),(9,12),C8AdaptiveRow.word 0 13 12 9 6 5 4)]),
  ([(8,10),(3,11),(1,7),(2,8),(0,10),(4,12)],[.inl ((8,10),(3,11),C8RimCover.word 3 4 5 6 7 8 10 11),.inl ((8,10),(1,7),C8RimCover.word 7 8 10 11 12 13 0 1),.inl ((8,10),(2,8),C8RimCover.word 10 11 12 13 0 1 2 8),.inr ((8,10),(0,10),C8AdaptiveRow.word 0 10 8 7 6 5 4),.inl ((8,10),(4,12),C8RimCover.word 4 5 6 7 8 10 11 12),.inl ((3,11),(1,7),C8RimCover.word 1 2 3 11 10 9 8 7),.inr ((3,11),(2,8),C8AdaptiveRow.word 2 8 9 10 11 3 4),.inr ((3,11),(0,10),C8AdaptiveRow.word 2 1 0 10 11 3 4),.inr ((3,11),(4,12),C8AdaptiveRow.word 0 1 2 3 11 12 4),.inr ((1,7),(2,8),C8AdaptiveRow.word 0 1 7 8 2 3 4),.inr ((1,7),(0,10),C8AdaptiveRow.word 0 10 9 8 7 1 2),.inl ((1,7),(4,12),C8RimCover.word 4 5 6 7 1 0 13 12),.inr ((2,8),(0,10),C8AdaptiveRow.word 0 10 9 8 2 3 4),.inl ((2,8),(4,12),C8RimCover.word 2 3 4 12 11 10 9 8),.inl ((0,10),(4,12),C8RimCover.word 0 1 2 3 4 12 11 10)]),
  ([(7,9),(2,10),(3,9),(5,13)],[.inl ((7,9),(2,10),C8RimCover.word 2 3 4 5 6 7 9 10),.inr ((7,9),(3,9),C8AdaptiveRow.word 2 3 9 7 6 5 4),.inl ((7,9),(5,13),C8RimCover.word 5 6 7 9 10 11 12 13),.inr ((2,10),(3,9),C8AdaptiveRow.word 0 1 2 10 9 3 4),.inl ((2,10),(5,13),C8RimCover.word 2 3 4 5 13 12 11 10),.inl ((3,9),(5,13),C8RimCover.word 3 4 5 13 12 11 10 9)]),
  ([(9,11),(1,9),(0,6),(4,10)],[.inr ((9,11),(1,9),C8AdaptiveRow.word 0 13 12 11 9 1 2),.inl ((9,11),(0,6),C8RimCover.word 6 7 8 9 11 12 13 0),.inl ((9,11),(4,10),C8RimCover.word 4 5 6 7 8 9 11 10),.inr ((1,9),(0,6),C8AdaptiveRow.word 0 6 7 8 9 1 2),.inr ((1,9),(4,10),C8AdaptiveRow.word 0 1 9 10 4 3 2),.inl ((0,6),(4,10),C8RimCover.word 4 5 6 0 13 12 11 10)]),
  ([(10,12),(1,11),(5,9)],[.inr ((10,12),(1,11),C8AdaptiveRow.word 0 13 12 10 11 1 2),.inr ((10,12),(5,9),C8AdaptiveRow.word 0 13 12 10 9 5 4),.inl ((1,11),(5,9),C8RimCover.word 1 2 3 4 5 9 10 11)]),
  ([(2,4),(0,8),(5,11)],[.inl ((2,4),(0,8),C8RimCover.word 0 1 2 4 5 6 7 8),.inl ((2,4),(5,11),C8RimCover.word 4 5 11 12 13 0 1 2),.inl ((0,8),(5,11),C8RimCover.word 5 6 7 8 0 13 12 11)]),
  ([(0,2),(3,7),(6,12)],[.inr ((0,2),(3,7),C8AdaptiveRow.word 0 2 3 7 6 5 4),.inl ((0,2),(6,12),C8RimCover.word 2 3 4 5 6 12 13 0),.inl ((3,7),(6,12),C8RimCover.word 6 7 3 2 1 0 13 12)]),
  ([(1,3),(7,13),(2,6),(2,12)],[.inl ((1,3),(7,13),C8RimCover.word 3 4 5 6 7 13 0 1),.inr ((1,3),(2,6),C8AdaptiveRow.word 0 1 3 2 6 5 4),.inr ((1,3),(2,12),C8AdaptiveRow.word 0 13 12 2 1 3 4),.inr ((7,13),(2,6),C8AdaptiveRow.word 0 13 7 6 2 3 4),.inl ((7,13),(2,12),C8RimCover.word 2 3 4 5 6 7 13 12),.inl ((2,6),(2,12),C8RimCover.word 6 7 8 9 10 11 12 2)]),
  ([(6,8),(8,12)],[.inr ((6,8),(8,12),C8AdaptiveRow.word 0 13 12 8 6 5 4)]),
  ([(5,7),(7,11)],[.inr ((5,7),(7,11),C8AdaptiveRow.word 0 13 12 11 7 5 4)]),
  ([(11,13),(4,8)],[.inr ((11,13),(4,8),C8AdaptiveRow.word 0 13 11 10 9 8 4)]),
  ([(0,4),(6,10),(9,13)],[.inl ((0,4),(6,10),C8RimCover.word 4 5 6 10 11 12 13 0),.inl ((0,4),(9,13),C8RimCover.word 4 5 6 7 8 9 13 0),.inl ((6,10),(9,13),C8RimCover.word 6 7 8 9 13 12 11 10)]),
  ([(0,12),(1,13)],[.inr ((0,12),(1,13),C8AdaptiveRow.word 0 12 13 1 2 3 4)]),
  ([(1,5),(4,6)],[.inr ((1,5),(4,6),C8AdaptiveRow.word 0 1 5 6 4 3 2)]),
  ([(3,13),(3,5)],[.inr ((3,13),(3,5),C8AdaptiveRow.word 2 1 0 13 3 5 4)]),
]⟩
private theorem check0 : C8AdaptiveRimCover.Checked p0 cover0 35 := by
  constructor <;> decide +kernel

private def p1 : List (Fin 14) := [0,2,5]
private def cover1 : C8AdaptiveRimCover.Plan 14 := ⟨[⟨2,5,(0,8),2,true,false⟩,⟨0,5,(0,10),0,false,false⟩,⟨0,2,(1,6),1,false,false⟩,⟨2,5,(1,9),1,true,false⟩,⟨0,2,(1,10),4,true,true⟩,⟨0,5,(1,13),1,true,true⟩,⟨0,5,(2,8),2,false,false⟩,⟨2,5,(2,10),0,false,false⟩,⟨0,5,(2,12),2,true,true⟩,⟨0,5,(3,7),3,false,false⟩,⟨2,5,(3,9),1,false,false⟩,⟨0,5,(3,11),3,true,true⟩,⟨2,5,(3,13),3,true,true⟩,⟨0,5,(4,6),4,false,false⟩,⟨2,5,(4,8),2,false,false⟩,⟨0,5,(4,10),4,true,true⟩,⟨2,5,(4,12),4,true,true⟩,⟨0,5,(5,9),5,true,false⟩,⟨2,5,(5,11),5,true,false⟩,⟨0,5,(6,10),4,true,false⟩,⟨2,5,(6,12),4,true,false⟩,⟨0,5,(7,11),3,true,false⟩,⟨2,5,(7,13),3,true,false⟩,⟨0,5,(8,12),2,true,false⟩,⟨0,5,(9,13),1,true,false⟩],[
  ([(1,5),(1,11),(3,12)],[.inl ((1,5),(1,11),C8RimCover.word 5 6 7 8 9 10 11 1),.inr ((1,5),(3,12),C8AdaptiveRow.word 0 13 12 3 2 1 5),.inr ((1,11),(3,12),C8AdaptiveRow.word 0 1 11 12 3 4 5)]),
  ([(3,5),(1,12),(1,7)],[.inr ((3,5),(1,12),C8AdaptiveRow.word 0 13 12 1 2 3 5),.inr ((3,5),(1,7),C8AdaptiveRow.word 0 1 7 6 5 3 2),.inr ((1,12),(1,7),C8AdaptiveRow.word 0 13 12 1 7 6 5)]),
  ([(2,4),(2,11),(3,6)],[.inr ((2,4),(2,11),C8AdaptiveRow.word 0 13 12 11 2 4 5),.inr ((2,4),(3,6),C8AdaptiveRow.word 0 1 2 4 3 6 5),.inl ((2,11),(3,6),C8RimCover.word 2 3 6 7 8 9 10 11)]),
  ([(0,4),(2,7)],[.inr ((0,4),(2,7),C8AdaptiveRow.word 0 4 3 2 7 6 5)]),
  ([(2,5),(4,9),(7,12)],[.inl ((2,5),(4,9),C8RimCover.word 2 3 4 9 8 7 6 5),.inl ((2,5),(7,12),C8RimCover.word 5 6 7 12 13 0 1 2),.inl ((4,9),(7,12),C8RimCover.word 4 5 6 7 12 11 10 9)]),
  ([(0,3),(0,9),(6,11)],[.inl ((0,3),(0,9),C8RimCover.word 3 4 5 6 7 8 9 0),.inl ((0,3),(6,11),C8RimCover.word 3 4 5 6 11 12 13 0),.inl ((0,9),(6,11),C8RimCover.word 6 7 8 9 0 13 12 11)]),
  ([(0,2),(8,13),(4,7)],[.inr ((0,2),(8,13),C8AdaptiveRow.word 2 0 13 8 7 6 5),.inr ((0,2),(4,7),C8AdaptiveRow.word 0 2 3 4 7 6 5),.inl ((8,13),(4,7),C8RimCover.word 7 8 13 0 1 2 3 4)]),
  ([(2,13),(0,12),(5,10)],[.inr ((2,13),(0,12),C8AdaptiveRow.word 0 12 13 2 3 4 5),.inl ((2,13),(5,10),C8RimCover.word 2 3 4 5 10 11 12 13),.inr ((0,12),(5,10),C8AdaptiveRow.word 2 1 0 12 11 10 5)]),
  ([(1,4),(3,8),(0,6)],[.inl ((1,4),(3,8),C8RimCover.word 1 2 3 8 7 6 5 4),.inr ((1,4),(0,6),C8AdaptiveRow.word 2 3 4 1 0 6 5),.inr ((3,8),(0,6),C8AdaptiveRow.word 0 6 7 8 3 4 5)]),
  ([(2,6),(4,13),(1,3)],[.inr ((2,6),(4,13),C8AdaptiveRow.word 0 13 4 3 2 6 5),.inr ((2,6),(1,3),C8AdaptiveRow.word 0 1 3 4 5 6 2),.inr ((4,13),(1,3),C8AdaptiveRow.word 2 3 1 0 13 4 5)]),
  ([(9,12),(7,9)],[.inr ((9,12),(7,9),C8AdaptiveRow.word 0 13 12 9 7 6 5)]),
  ([(7,10),(5,7)],[.inr ((7,10),(5,7),C8AdaptiveRow.word 0 13 12 11 10 7 5)]),
  ([(8,11),(6,8)],[.inr ((8,11),(6,8),C8AdaptiveRow.word 0 13 12 11 8 6 5)]),
  ([(10,13),(0,5)],[.inl ((10,13),(0,5),C8RimCover.word 5 6 7 8 9 10 13 0)]),
  ([(11,13),(6,9)],[.inr ((11,13),(6,9),C8AdaptiveRow.word 0 13 11 10 9 6 5)]),
  ([(10,12),(5,13)],[.inl ((10,12),(5,13),C8RimCover.word 5 6 7 8 9 10 12 13)]),
  ([(5,8),(8,10)],[.inr ((5,8),(8,10),C8AdaptiveRow.word 0 13 12 11 10 8 5)]),
  ([(9,11),(0,11)],[.inr ((9,11),(0,11),C8AdaptiveRow.word 0 11 9 8 7 6 5)]),
]⟩
private theorem check1 : C8AdaptiveRimCover.Checked p1 cover1 35 := by
  constructor <;> decide +kernel

private def p2 : List (Fin 14) := [0,2,7]
private def cover2 : C8AdaptiveRimCover.Plan 14 := ⟨[⟨0,7,(0,2),0,false,true⟩,⟨2,7,(0,4),2,true,true⟩,⟨2,7,(0,10),2,true,false⟩,⟨0,7,(0,12),0,false,false⟩,⟨2,7,(1,3),1,true,true⟩,⟨0,2,(1,6),1,false,false⟩,⟨0,2,(1,10),4,true,true⟩,⟨2,7,(1,11),1,true,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨0,7,(2,10),2,false,false⟩,⟨2,7,(2,12),0,false,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨0,7,(3,9),3,false,false⟩,⟨2,7,(3,11),1,false,false⟩,⟨0,7,(3,13),1,true,true⟩,⟨0,7,(4,6),4,false,true⟩,⟨0,7,(4,8),4,false,false⟩,⟨2,7,(4,10),2,false,false⟩,⟨0,7,(4,12),2,true,true⟩,⟨0,7,(5,7),5,false,false⟩,⟨2,7,(5,9),3,false,false⟩,⟨0,7,(5,11),3,true,true⟩,⟨2,7,(5,13),3,true,true⟩,⟨2,7,(6,8),4,false,false⟩,⟨0,7,(6,10),4,true,true⟩,⟨2,7,(6,12),4,true,true⟩,⟨0,7,(7,9),5,true,false⟩,⟨2,7,(7,11),5,true,false⟩,⟨0,7,(8,10),4,true,false⟩,⟨2,7,(8,12),4,true,false⟩,⟨0,7,(9,11),3,true,false⟩,⟨2,7,(9,13),3,true,false⟩,⟨0,7,(10,12),2,true,false⟩,⟨0,7,(11,13),1,true,false⟩],[
  ([(4,13),(1,13),(3,8),(7,10),(0,8)],[.inr ((4,13),(1,13),C8AdaptiveRow.word 0 1 13 4 5 6 7),.inl ((4,13),(3,8),C8RimCover.word 3 4 13 12 11 10 9 8),.inl ((4,13),(7,10),C8RimCover.word 4 5 6 7 10 11 12 13),.inr ((4,13),(0,8),C8AdaptiveRow.word 2 3 4 13 0 8 7),.inr ((1,13),(3,8),C8AdaptiveRow.word 0 13 1 2 3 8 7),.inr ((1,13),(7,10),C8AdaptiveRow.word 0 1 13 12 11 10 7),.inl ((1,13),(0,8),C8RimCover.word 0 1 13 12 11 10 9 8),.inl ((3,8),(7,10),C8RimCover.word 3 4 5 6 7 10 9 8),.inr ((3,8),(0,8),C8AdaptiveRow.word 0 8 3 4 5 6 7),.inr ((7,10),(0,8),C8AdaptiveRow.word 2 1 0 8 9 10 7)]),
  ([(3,12),(1,4),(3,6),(8,13)],[.inr ((3,12),(1,4),C8AdaptiveRow.word 0 13 12 3 4 1 2),.inl ((3,12),(3,6),C8RimCover.word 6 7 8 9 10 11 12 3),.inl ((3,12),(8,13),C8RimCover.word 3 4 5 6 7 8 13 12),.inr ((1,4),(3,6),C8AdaptiveRow.word 0 1 4 5 6 3 2),.inl ((1,4),(8,13),C8RimCover.word 4 5 6 7 8 13 0 1),.inl ((3,6),(8,13),C8RimCover.word 6 7 8 13 0 1 2 3)]),
  ([(0,5),(2,11),(5,8),(2,6)],[.inl ((0,5),(2,11),C8RimCover.word 2 3 4 5 0 13 12 11),.inl ((0,5),(5,8),C8RimCover.word 8 9 10 11 12 13 0 5),.inr ((0,5),(2,6),C8AdaptiveRow.word 0 5 4 3 2 6 7),.inl ((2,11),(5,8),C8RimCover.word 2 3 4 5 8 9 10 11),.inr ((2,11),(2,6),C8AdaptiveRow.word 0 13 12 11 2 6 7),.inr ((5,8),(2,6),C8AdaptiveRow.word 0 1 2 6 5 8 7)]),
  ([(4,9),(7,12),(1,9),(2,13)],[.inl ((4,9),(7,12),C8RimCover.word 4 5 6 7 12 11 10 9),.inr ((4,9),(1,9),C8AdaptiveRow.word 0 1 9 4 5 6 7),.inl ((4,9),(2,13),C8RimCover.word 2 3 4 9 10 11 12 13),.inr ((7,12),(1,9),C8AdaptiveRow.word 0 1 9 10 11 12 7),.inl ((7,12),(2,13),C8RimCover.word 2 3 4 5 6 7 12 13),.inr ((1,9),(2,13),C8AdaptiveRow.word 0 13 2 1 9 8 7)]),
  ([(5,10),(2,7),(1,12),(10,13)],[.inl ((5,10),(2,7),C8RimCover.word 2 3 4 5 10 9 8 7),.inl ((5,10),(1,12),C8RimCover.word 1 2 3 4 5 10 11 12),.inl ((5,10),(10,13),C8RimCover.word 13 0 1 2 3 4 5 10),.inl ((2,7),(1,12),C8RimCover.word 1 2 7 8 9 10 11 12),.inl ((2,7),(10,13),C8RimCover.word 7 8 9 10 13 0 1 2),.inr ((1,12),(10,13),C8AdaptiveRow.word 0 13 10 11 12 1 2)]),
  ([(6,11),(0,9),(0,3)],[.inl ((6,11),(0,9),C8RimCover.word 6 7 8 9 0 13 12 11),.inl ((6,11),(0,3),C8RimCover.word 3 4 5 6 11 12 13 0),.inl ((0,9),(0,3),C8RimCover.word 3 4 5 6 7 8 9 0)]),
  ([(1,5),(2,8),(6,9)],[.inr ((1,5),(2,8),C8AdaptiveRow.word 0 1 5 6 7 8 2),.inr ((1,5),(6,9),C8AdaptiveRow.word 0 1 5 6 9 8 7),.inr ((2,8),(6,9),C8AdaptiveRow.word 0 1 2 8 9 6 7)]),
  ([(7,13),(0,11)],[.inr ((7,13),(0,11),C8AdaptiveRow.word 2 1 0 11 12 13 7)]),
  ([(4,7),(0,6)],[.inr ((4,7),(0,6),C8AdaptiveRow.word 2 1 0 6 5 4 7)]),
  ([(3,7),(2,5)],[.inr ((3,7),(2,5),C8AdaptiveRow.word 0 1 2 5 4 3 7)]),
  ([(1,7)],[]),
  ([(9,12)],[]),
  ([(8,11)],[]),
]⟩
private theorem check2 : C8AdaptiveRimCover.Checked p2 cover2 35 := by
  constructor <;> decide +kernel

private def p3 : List (Fin 14) := [0,2,9]
private def cover3 : C8AdaptiveRimCover.Plan 14 := ⟨[⟨2,9,(0,2),0,false,false⟩,⟨0,9,(0,4),0,false,true⟩,⟨2,9,(0,6),2,true,true⟩,⟨2,9,(0,12),2,true,false⟩,⟨2,9,(1,5),1,true,true⟩,⟨0,2,(1,6),1,false,false⟩,⟨0,2,(1,10),4,true,true⟩,⟨2,9,(1,13),1,true,false⟩,⟨2,9,(2,4),0,false,true⟩,⟨0,9,(2,6),2,false,true⟩,⟨0,9,(2,12),2,false,false⟩,⟨2,9,(3,5),1,false,true⟩,⟨0,9,(3,7),3,false,true⟩,⟨0,9,(3,11),3,false,false⟩,⟨2,9,(3,13),1,false,false⟩,⟨2,9,(4,6),2,false,true⟩,⟨0,9,(4,8),4,false,true⟩,⟨0,9,(4,10),4,false,false⟩,⟨2,9,(4,12),2,false,false⟩,⟨2,9,(5,7),3,false,true⟩,⟨0,9,(5,9),5,false,false⟩,⟨2,9,(5,11),3,false,false⟩,⟨0,9,(5,13),1,true,true⟩,⟨2,9,(6,8),4,false,true⟩,⟨2,9,(6,10),4,false,false⟩,⟨0,9,(6,12),2,true,true⟩,⟨2,9,(7,9),5,false,false⟩,⟨0,9,(7,11),3,true,true⟩,⟨2,9,(7,13),3,true,true⟩,⟨0,9,(8,10),4,true,true⟩,⟨2,9,(8,12),4,true,true⟩,⟨2,9,(9,11),5,true,false⟩,⟨2,9,(10,12),4,true,false⟩,⟨2,9,(11,13),3,true,false⟩],[
  ([(3,12),(1,3),(8,13),(6,9),(0,8)],[.inr ((3,12),(1,3),C8AdaptiveRow.word 0 1 3 12 11 10 9),.inl ((3,12),(8,13),C8RimCover.word 3 4 5 6 7 8 13 12),.inl ((3,12),(6,9),C8RimCover.word 3 4 5 6 9 10 11 12),.inr ((3,12),(0,8),C8AdaptiveRow.word 2 3 12 13 0 8 9),.inr ((1,3),(8,13),C8AdaptiveRow.word 2 3 1 0 13 8 9),.inr ((1,3),(6,9),C8AdaptiveRow.word 0 1 3 4 5 6 9),.inl ((1,3),(0,8),C8RimCover.word 0 1 3 4 5 6 7 8),.inl ((8,13),(6,9),C8RimCover.word 6 7 8 13 12 11 10 9),.inr ((8,13),(0,8),C8AdaptiveRow.word 0 8 13 12 11 10 9),.inr ((6,9),(0,8),C8AdaptiveRow.word 2 1 0 8 7 6 9)]),
  ([(4,13),(1,12),(10,13),(2,7)],[.inr ((4,13),(1,12),C8AdaptiveRow.word 0 1 12 13 4 3 2),.inl ((4,13),(10,13),C8RimCover.word 4 5 6 7 8 9 10 13),.inl ((4,13),(2,7),C8RimCover.word 4 5 6 7 2 1 0 13),.inr ((1,12),(10,13),C8AdaptiveRow.word 0 13 10 11 12 1 2),.inl ((1,12),(2,7),C8RimCover.word 1 2 7 8 9 10 11 12),.inl ((10,13),(2,7),C8RimCover.word 7 8 9 10 13 0 1 2)]),
  ([(2,11),(0,5),(0,10),(8,11)],[.inl ((2,11),(0,5),C8RimCover.word 2 3 4 5 0 13 12 11),.inr ((2,11),(0,10),C8AdaptiveRow.word 2 11 12 13 0 10 9),.inl ((2,11),(8,11),C8RimCover.word 2 3 4 5 6 7 8 11),.inr ((0,5),(0,10),C8AdaptiveRow.word 2 3 4 5 0 10 9),.inl ((0,5),(8,11),C8RimCover.word 5 6 7 8 11 12 13 0),.inr ((0,10),(8,11),C8AdaptiveRow.word 2 1 0 10 11 8 9)]),
  ([(7,12),(4,9),(1,7),(2,13)],[.inl ((7,12),(4,9),C8RimCover.word 4 5 6 7 12 11 10 9),.inr ((7,12),(1,7),C8AdaptiveRow.word 0 1 7 12 11 10 9),.inl ((7,12),(2,13),C8RimCover.word 2 3 4 5 6 7 12 13),.inr ((4,9),(1,7),C8AdaptiveRow.word 0 1 7 6 5 4 9),.inl ((4,9),(2,13),C8RimCover.word 2 3 4 9 10 11 12 13),.inr ((1,7),(2,13),C8AdaptiveRow.word 0 13 2 1 7 8 9)]),
  ([(6,11),(0,9),(1,4),(3,6)],[.inl ((6,11),(0,9),C8RimCover.word 6 7 8 9 0 13 12 11),.inl ((6,11),(1,4),C8RimCover.word 4 5 6 11 12 13 0 1),.inl ((6,11),(3,6),C8RimCover.word 11 12 13 0 1 2 3 6),.inl ((0,9),(1,4),C8RimCover.word 0 1 4 5 6 7 8 9),.inl ((0,9),(3,6),C8RimCover.word 0 1 2 3 6 7 8 9),.inr ((1,4),(3,6),C8AdaptiveRow.word 0 1 4 5 6 3 2)]),
  ([(5,10),(2,10),(9,12)],[.inr ((5,10),(2,10),C8AdaptiveRow.word 2 10 5 6 7 8 9),.inl ((5,10),(9,12),C8RimCover.word 5 6 7 8 9 12 11 10),.inr ((2,10),(9,12),C8AdaptiveRow.word 0 1 2 10 11 12 9)]),
  ([(1,11),(7,10),(2,8)],[.inr ((1,11),(7,10),C8AdaptiveRow.word 0 1 11 10 7 8 9),.inr ((1,11),(2,8),C8AdaptiveRow.word 0 1 11 10 9 8 2),.inr ((7,10),(2,8),C8AdaptiveRow.word 0 1 2 8 7 10 9)]),
  ([(3,8),(0,3)],[.inl ((3,8),(0,3),C8RimCover.word 8 9 10 11 12 13 0 3)]),
  ([(2,5),(3,9)],[.inr ((2,5),(3,9),C8AdaptiveRow.word 0 1 2 5 4 3 9)]),
  ([(0,11),(9,13)],[.inr ((0,11),(9,13),C8AdaptiveRow.word 2 1 0 11 12 13 9)]),
  ([(4,7)],[]),
  ([(1,9)],[]),
  ([(5,8)],[]),
]⟩
private theorem check3 : C8AdaptiveRimCover.Checked p3 cover3 35 := by
  constructor <;> decide +kernel

private def p4 : List (Fin 14) := [0,2,11]
private def cover4 : C8AdaptiveRimCover.Plan 14 := ⟨[⟨2,11,(0,4),2,false,false⟩,⟨0,11,(0,6),0,false,true⟩,⟨2,11,(0,8),2,true,true⟩,⟨2,11,(1,3),1,false,false⟩,⟨0,2,(1,6),1,false,false⟩,⟨2,11,(1,7),1,true,true⟩,⟨0,2,(1,10),4,true,true⟩,⟨2,11,(2,6),0,false,true⟩,⟨0,11,(2,8),2,false,true⟩,⟨2,11,(3,7),1,false,true⟩,⟨0,11,(3,9),3,false,true⟩,⟨0,11,(3,13),3,false,false⟩,⟨2,11,(4,8),2,false,true⟩,⟨0,11,(4,10),4,false,true⟩,⟨0,11,(4,12),4,false,false⟩,⟨2,11,(5,9),3,false,true⟩,⟨0,11,(5,11),5,false,false⟩,⟨2,11,(5,13),3,false,false⟩,⟨2,11,(6,10),4,false,true⟩,⟨2,11,(6,12),4,false,false⟩,⟨2,11,(7,11),5,false,false⟩,⟨0,11,(7,13),1,true,true⟩,⟨0,11,(8,12),2,true,true⟩,⟨2,11,(9,13),3,true,true⟩,⟨2,11,(10,12),4,true,true⟩],[
  ([(1,11),(1,5),(0,5)],[.inl ((1,11),(1,5),C8RimCover.word 5 6 7 8 9 10 11 1),.inr ((1,11),(0,5),C8AdaptiveRow.word 0 5 4 3 2 1 11),.inr ((1,5),(0,5),C8AdaptiveRow.word 2 1 5 0 13 12 11)]),
  ([(11,13),(1,4),(1,9)],[.inr ((11,13),(1,4),C8AdaptiveRow.word 2 3 4 1 0 13 11),.inr ((11,13),(1,9),C8AdaptiveRow.word 0 13 11 10 9 1 2),.inr ((1,4),(1,9),C8AdaptiveRow.word 2 3 4 1 9 10 11)]),
  ([(0,12),(4,13),(9,12)],[.inr ((0,12),(4,13),C8AdaptiveRow.word 2 3 4 13 0 12 11),.inr ((0,12),(9,12),C8AdaptiveRow.word 2 1 0 12 9 10 11),.inl ((4,13),(9,12),C8RimCover.word 4 5 6 7 8 9 12 13)]),
  ([(2,12),(10,13)],[.inr ((2,12),(10,13),C8AdaptiveRow.word 0 1 2 12 13 10 11)]),
  ([(0,2),(6,11),(3,8)],[.inr ((0,2),(6,11),C8AdaptiveRow.word 0 2 3 4 5 6 11),.inr ((0,2),(3,8),C8AdaptiveRow.word 0 2 3 8 9 10 11),.inl ((6,11),(3,8),C8RimCover.word 3 4 5 6 11 10 9 8)]),
  ([(0,11),(4,9),(7,12)],[.inl ((0,11),(4,9),C8RimCover.word 0 1 2 3 4 9 10 11),.inl ((0,11),(7,12),C8RimCover.word 7 8 9 10 11 0 13 12),.inl ((4,9),(7,12),C8RimCover.word 4 5 6 7 12 11 10 9)]),
  ([(2,13),(5,10),(2,7)],[.inl ((2,13),(5,10),C8RimCover.word 2 3 4 5 10 11 12 13),.inl ((2,13),(2,7),C8RimCover.word 7 8 9 10 11 12 13 2),.inl ((5,10),(2,7),C8RimCover.word 2 3 4 5 10 9 8 7)]),
  ([(0,3),(1,13),(0,9)],[.inr ((0,3),(1,13),C8AdaptiveRow.word 0 3 2 1 13 12 11),.inl ((0,3),(0,9),C8RimCover.word 3 4 5 6 7 8 9 0),.inr ((1,13),(0,9),C8AdaptiveRow.word 2 1 13 0 9 10 11)]),
  ([(0,10),(8,13),(1,12)],[.inr ((0,10),(8,13),C8AdaptiveRow.word 0 10 9 8 13 12 11),.inr ((0,10),(1,12),C8AdaptiveRow.word 2 1 12 13 0 10 11),.inl ((8,13),(1,12),C8RimCover.word 8 9 10 11 12 1 0 13)]),
  ([(5,7),(2,5),(3,11)],[.inr ((5,7),(2,5),C8AdaptiveRow.word 2 5 7 8 9 10 11),.inl ((5,7),(3,11),C8RimCover.word 3 4 5 7 8 9 10 11),.inr ((2,5),(3,11),C8AdaptiveRow.word 0 1 2 5 4 3 11)]),
  ([(7,9),(4,7)],[.inr ((7,9),(4,7),C8AdaptiveRow.word 2 3 4 7 9 10 11)]),
  ([(8,10),(3,6)],[.inr ((8,10),(3,6),C8AdaptiveRow.word 2 3 6 7 8 10 11)]),
  ([(6,8),(2,10),(8,11)],[.inl ((6,8),(2,10),C8RimCover.word 2 3 4 5 6 8 9 10),.inr ((6,8),(8,11),C8AdaptiveRow.word 2 3 4 5 6 8 11),.inr ((2,10),(8,11),C8AdaptiveRow.word 0 1 2 10 9 8 11)]),
  ([(4,6),(6,9)],[.inr ((4,6),(6,9),C8AdaptiveRow.word 2 3 4 6 9 10 11)]),
  ([(9,11),(5,8)],[.inr ((9,11),(5,8),C8AdaptiveRow.word 2 3 4 5 8 9 11)]),
  ([(2,11),(7,10)],[.inl ((2,11),(7,10),C8RimCover.word 2 3 4 5 6 7 10 11)]),
  ([(3,5)],[]),
  ([(2,4),(3,12)],[.inr ((2,4),(3,12),C8AdaptiveRow.word 0 1 2 4 3 12 11)]),
]⟩
private theorem check4 : C8AdaptiveRimCover.Checked p4 cover4 35 := by
  constructor <;> decide +kernel

private def p5 : List (Fin 14) := [0,2,12]
private def cover5 : C8AdaptiveRimCover.Plan 14 := ⟨[⟨2,12,(0,5),3,false,false⟩,⟨2,12,(0,9),2,true,true⟩,⟨2,12,(1,4),2,false,false⟩,⟨0,2,(1,6),1,false,false⟩,⟨0,2,(1,10),4,true,true⟩,⟨2,12,(2,7),0,false,true⟩,⟨2,12,(3,8),1,false,true⟩,⟨2,12,(4,9),2,false,true⟩,⟨0,12,(4,13),4,false,false⟩,⟨2,12,(5,10),3,false,true⟩,⟨2,12,(6,11),4,false,true⟩,⟨2,12,(7,12),5,false,false⟩,⟨0,12,(8,13),1,true,true⟩,⟨2,12,(10,13),3,true,true⟩],[
  ([(2,13)],[]),
  ([(1,12)],[]),
  ([(0,11),(9,12)],[.inr ((0,11),(9,12),C8AdaptiveRow.word 2 1 0 11 10 9 12)]),
  ([(0,3),(2,5)],[.inr ((0,3),(2,5),C8AdaptiveRow.word 2 5 4 3 0 13 12)]),
  ([(6,9),(3,6),(2,11)],[.inr ((6,9),(3,6),C8AdaptiveRow.word 2 3 6 9 10 11 12),.inl ((6,9),(2,11),C8RimCover.word 2 3 4 5 6 9 10 11),.inl ((3,6),(2,11),C8RimCover.word 2 3 6 7 8 9 10 11)]),
  ([(7,10),(4,7),(3,12)],[.inr ((7,10),(4,7),C8AdaptiveRow.word 2 3 4 7 10 11 12),.inl ((7,10),(3,12),C8RimCover.word 3 4 5 6 7 10 11 12),.inl ((4,7),(3,12),C8RimCover.word 3 4 7 8 9 10 11 12)]),
  ([(5,8),(8,11)],[.inr ((5,8),(8,11),C8AdaptiveRow.word 2 3 4 5 8 11 12)]),
  ([(0,2),(0,8),(1,9),(7,13),(6,12),(3,9)],[.inl ((0,2),(0,8),C8RimCover.word 2 3 4 5 6 7 8 0),.inl ((0,2),(1,9),C8RimCover.word 1 2 0 13 12 11 10 9),.inl ((0,2),(7,13),C8RimCover.word 2 3 4 5 6 7 13 0),.inl ((0,2),(6,12),C8RimCover.word 2 3 4 5 6 12 13 0),.inl ((0,2),(3,9),C8RimCover.word 2 3 9 10 11 12 13 0),.inr ((0,8),(1,9),C8AdaptiveRow.word 2 1 9 8 0 13 12),.inr ((0,8),(7,13),C8AdaptiveRow.word 2 1 0 8 7 13 12),.inr ((0,8),(6,12),C8AdaptiveRow.word 2 1 0 8 7 6 12),.inr ((0,8),(3,9),C8AdaptiveRow.word 2 3 9 8 0 13 12),.inr ((1,9),(7,13),C8AdaptiveRow.word 0 1 9 8 7 13 12),.inl ((1,9),(6,12),C8RimCover.word 6 7 8 9 1 0 13 12),.inr ((1,9),(3,9),C8AdaptiveRow.word 2 3 9 1 0 13 12),.inr ((7,13),(6,12),C8AdaptiveRow.word 2 1 0 13 7 6 12),.inl ((7,13),(3,9),C8RimCover.word 7 8 9 3 2 1 0 13),.inl ((6,12),(3,9),C8RimCover.word 3 4 5 6 12 11 10 9)]),
  ([(0,12),(0,6),(5,13),(1,7),(5,11),(2,8)],[.inl ((0,12),(0,6),C8RimCover.word 6 7 8 9 10 11 12 0),.inl ((0,12),(5,13),C8RimCover.word 0 1 2 3 4 5 13 12),.inl ((0,12),(1,7),C8RimCover.word 0 1 7 8 9 10 11 12),.inl ((0,12),(5,11),C8RimCover.word 0 1 2 3 4 5 11 12),.inl ((0,12),(2,8),C8RimCover.word 0 1 2 8 9 10 11 12),.inr ((0,6),(5,13),C8AdaptiveRow.word 2 1 0 6 5 13 12),.inr ((0,6),(1,7),C8AdaptiveRow.word 2 1 7 6 0 13 12),.inr ((0,6),(5,11),C8AdaptiveRow.word 2 1 0 6 5 11 12),.inr ((0,6),(2,8),C8AdaptiveRow.word 2 8 7 6 0 13 12),.inr ((5,13),(1,7),C8AdaptiveRow.word 0 1 7 6 5 13 12),.inr ((5,13),(5,11),C8AdaptiveRow.word 2 1 0 13 5 11 12),.inl ((5,13),(2,8),C8RimCover.word 5 6 7 8 2 1 0 13),.inl ((1,7),(5,11),C8RimCover.word 5 6 7 1 0 13 12 11),.inr ((1,7),(2,8),C8AdaptiveRow.word 2 8 7 1 0 13 12),.inl ((5,11),(2,8),C8RimCover.word 2 3 4 5 11 10 9 8)]),
  ([(5,7),(2,10),(7,11)],[.inl ((5,7),(2,10),C8RimCover.word 2 3 4 5 7 8 9 10),.inr ((5,7),(7,11),C8AdaptiveRow.word 2 3 4 5 7 11 12),.inl ((2,10),(7,11),C8RimCover.word 2 3 4 5 6 7 11 10)]),
  ([(6,8),(2,6),(3,11),(8,12)],[.inr ((6,8),(2,6),C8AdaptiveRow.word 2 6 8 9 10 11 12),.inl ((6,8),(3,11),C8RimCover.word 3 4 5 6 8 9 10 11),.inr ((6,8),(8,12),C8AdaptiveRow.word 2 3 4 5 6 8 12),.inl ((2,6),(3,11),C8RimCover.word 2 3 11 10 9 8 7 6),.inl ((2,6),(8,12),C8RimCover.word 6 7 8 12 13 0 1 2),.inl ((3,11),(8,12),C8RimCover.word 3 4 5 6 7 8 12 11)]),
  ([(7,9),(3,7),(4,12)],[.inr ((7,9),(3,7),C8AdaptiveRow.word 2 3 7 9 10 11 12),.inl ((7,9),(4,12),C8RimCover.word 4 5 6 7 9 10 11 12),.inl ((3,7),(4,12),C8RimCover.word 3 4 12 11 10 9 8 7)]),
  ([(8,10),(4,8),(9,13)],[.inr ((8,10),(4,8),C8AdaptiveRow.word 2 3 4 8 10 11 12),.inr ((8,10),(9,13),C8AdaptiveRow.word 0 13 9 8 10 11 12),.inl ((4,8),(9,13),C8RimCover.word 8 9 13 0 1 2 3 4)]),
  ([(4,6),(6,10),(1,5)],[.inr ((4,6),(6,10),C8AdaptiveRow.word 2 3 4 6 10 11 12),.inr ((4,6),(1,5),C8AdaptiveRow.word 0 1 5 6 4 3 2),.inl ((6,10),(1,5),C8RimCover.word 5 6 10 11 12 13 0 1)]),
  ([(2,12),(5,9)],[.inl ((2,12),(5,9),C8RimCover.word 2 3 4 5 9 10 11 12)]),
  ([(9,11),(4,10),(0,10)],[.inl ((9,11),(4,10),C8RimCover.word 4 5 6 7 8 9 11 10),.inr ((9,11),(0,10),C8AdaptiveRow.word 2 1 0 10 9 11 12),.inr ((4,10),(0,10),C8AdaptiveRow.word 2 3 4 10 0 13 12)]),
  ([(3,5),(0,4)],[.inr ((3,5),(0,4),C8AdaptiveRow.word 2 3 5 4 0 13 12)]),
  ([(1,13)],[]),
  ([(10,12),(1,11)],[.inr ((10,12),(1,11),C8AdaptiveRow.word 0 13 12 10 11 1 2)]),
  ([(2,4),(3,13)],[.inr ((2,4),(3,13),C8AdaptiveRow.word 0 1 2 4 3 13 12)]),
  ([(1,3),(11,13)],[.inr ((1,3),(11,13),C8AdaptiveRow.word 2 3 1 0 13 11 12)]),
]⟩
private theorem check5 : C8AdaptiveRimCover.Checked p5 cover5 35 := by
  constructor <;> decide +kernel

private def p6 : List (Fin 14) := [0,3,5]
private def cover6 : C8AdaptiveRimCover.Plan 14 := ⟨[⟨0,3,(0,8),0,false,false⟩,⟨0,5,(0,10),0,false,false⟩,⟨0,3,(1,7),1,false,false⟩,⟨0,5,(1,9),1,false,false⟩,⟨0,3,(1,11),3,true,true⟩,⟨0,5,(1,13),1,true,true⟩,⟨0,3,(2,6),2,false,false⟩,⟨0,5,(2,8),2,false,false⟩,⟨0,3,(2,10),4,true,true⟩,⟨0,5,(2,12),2,true,true⟩,⟨0,5,(3,7),3,false,false⟩,⟨0,3,(3,9),5,true,false⟩,⟨0,5,(3,11),3,true,true⟩,⟨0,5,(4,6),4,false,false⟩,⟨3,5,(4,9),1,false,false⟩,⟨0,5,(4,10),4,true,true⟩,⟨3,5,(4,13),4,true,true⟩,⟨0,5,(5,9),5,true,false⟩,⟨0,3,(5,11),3,true,false⟩,⟨0,5,(6,10),4,true,false⟩,⟨0,3,(6,12),2,true,false⟩,⟨0,5,(7,11),3,true,false⟩,⟨0,3,(7,13),1,true,false⟩,⟨0,5,(8,12),2,true,false⟩,⟨0,5,(9,13),1,true,false⟩],[
  ([(0,4),(4,8),(2,7)],[.inl ((0,4),(4,8),C8RimCover.word 8 9 10 11 12 13 0 4),.inr ((0,4),(2,7),C8AdaptiveRow.word 0 4 3 2 7 6 5),.inr ((4,8),(2,7),C8AdaptiveRow.word 0 1 2 7 8 4 3)]),
  ([(0,2),(4,7),(1,6)],[.inr ((0,2),(4,7),C8AdaptiveRow.word 0 2 3 4 7 6 5),.inr ((0,2),(1,6),C8AdaptiveRow.word 0 2 1 6 5 4 3),.inr ((4,7),(1,6),C8AdaptiveRow.word 3 2 1 6 7 4 5)]),
  ([(1,3),(4,12),(2,13)],[.inr ((1,3),(4,12),C8AdaptiveRow.word 3 1 0 13 12 4 5),.inr ((1,3),(2,13),C8AdaptiveRow.word 0 13 2 1 3 4 5),.inr ((4,12),(2,13),C8AdaptiveRow.word 0 1 2 13 12 4 3)]),
  ([(1,5),(1,12),(3,8)],[.inr ((1,5),(1,12),C8AdaptiveRow.word 0 13 12 1 5 4 3),.inr ((1,5),(3,8),C8AdaptiveRow.word 0 1 5 6 7 8 3),.inl ((1,12),(3,8),C8RimCover.word 1 2 3 8 9 10 11 12)]),
  ([(0,3),(5,10),(0,9)],[.inl ((0,3),(5,10),C8RimCover.word 3 4 5 10 11 12 13 0),.inl ((0,3),(0,9),C8RimCover.word 3 4 5 6 7 8 9 0),.inl ((5,10),(0,9),C8RimCover.word 0 1 2 3 4 5 10 9)]),
  ([(3,5),(2,11),(8,13)],[.inr ((3,5),(2,11),C8AdaptiveRow.word 0 13 12 11 2 3 5),.inr ((3,5),(8,13),C8AdaptiveRow.word 0 13 8 7 6 5 3),.inl ((2,11),(8,13),C8RimCover.word 8 9 10 11 2 1 0 13)]),
  ([(3,13),(1,10),(1,4)],[.inr ((3,13),(1,10),C8AdaptiveRow.word 0 1 10 11 12 13 3),.inr ((3,13),(1,4),C8AdaptiveRow.word 0 13 3 2 1 4 5),.inl ((1,10),(1,4),C8RimCover.word 4 5 6 7 8 9 10 1)]),
  ([(2,5),(7,12)],[.inl ((2,5),(7,12),C8RimCover.word 5 6 7 12 13 0 1 2)]),
  ([(2,4),(3,12),(3,6)],[.inr ((2,4),(3,12),C8AdaptiveRow.word 0 13 12 3 2 4 5),.inr ((2,4),(3,6),C8AdaptiveRow.word 0 1 2 4 3 6 5),.inl ((3,12),(3,6),C8RimCover.word 6 7 8 9 10 11 12 3)]),
  ([(8,11),(11,13)],[.inr ((8,11),(11,13),C8AdaptiveRow.word 0 13 11 8 7 6 5)]),
  ([(6,9),(9,11)],[.inr ((6,9),(9,11),C8AdaptiveRow.word 0 13 12 11 9 6 5)]),
  ([(7,10),(0,5)],[.inl ((7,10),(0,5),C8RimCover.word 5 6 7 10 11 12 13 0)]),
  ([(10,12),(5,8),(0,6)],[.inr ((10,12),(5,8),C8AdaptiveRow.word 0 13 12 10 9 8 5),.inl ((10,12),(0,6),C8RimCover.word 6 7 8 9 10 12 13 0),.inr ((5,8),(0,6),C8AdaptiveRow.word 0 6 7 8 5 4 3)]),
  ([(0,12),(5,13)],[.inl ((0,12),(5,13),C8RimCover.word 0 1 2 3 4 5 13 12)]),
  ([(8,10),(10,13)],[.inr ((8,10),(10,13),C8AdaptiveRow.word 0 13 10 8 7 6 5)]),
  ([(6,8),(0,11)],[.inr ((6,8),(0,11),C8AdaptiveRow.word 0 11 10 9 8 6 5)]),
  ([(6,11),(5,7)],[.inr ((6,11),(5,7),C8AdaptiveRow.word 0 13 12 11 6 7 5)]),
  ([(7,9),(9,12)],[.inr ((7,9),(9,12),C8AdaptiveRow.word 0 13 12 9 7 6 5)]),
]⟩
private theorem check6 : C8AdaptiveRimCover.Checked p6 cover6 35 := by
  constructor <;> decide +kernel

private def p7 : List (Fin 14) := [0,3,7]
private def cover7 : C8AdaptiveRimCover.Plan 14 := ⟨[⟨0,7,(0,2),0,false,true⟩,⟨3,7,(0,5),3,true,true⟩,⟨0,3,(0,8),0,false,false⟩,⟨3,7,(0,9),3,true,false⟩,⟨0,7,(0,12),0,false,false⟩,⟨0,7,(1,3),1,false,true⟩,⟨3,7,(1,4),2,true,true⟩,⟨0,3,(1,7),1,false,false⟩,⟨3,7,(1,10),2,true,false⟩,⟨0,7,(1,11),1,false,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨0,3,(2,6),2,false,false⟩,⟨0,7,(2,10),2,false,false⟩,⟨3,7,(2,11),1,true,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨0,7,(3,9),3,false,false⟩,⟨3,7,(3,12),0,false,false⟩,⟨0,7,(3,13),1,true,true⟩,⟨0,7,(4,6),4,false,true⟩,⟨0,7,(4,8),4,false,false⟩,⟨0,3,(4,10),4,true,false⟩,⟨0,7,(4,12),2,true,true⟩,⟨0,7,(5,7),5,false,false⟩,⟨3,7,(5,10),2,false,false⟩,⟨0,7,(5,11),3,true,true⟩,⟨3,7,(6,9),3,false,false⟩,⟨0,7,(6,10),4,true,true⟩,⟨0,3,(6,12),2,true,false⟩,⟨0,7,(7,9),5,true,false⟩,⟨3,7,(7,12),5,true,false⟩,⟨0,3,(7,13),1,true,false⟩,⟨0,7,(8,10),4,true,false⟩,⟨3,7,(8,13),4,true,false⟩,⟨0,7,(9,11),3,true,false⟩,⟨0,7,(10,12),2,true,false⟩,⟨0,7,(11,13),1,true,false⟩],[
  ([(3,8),(6,11),(1,12)],[.inl ((3,8),(6,11),C8RimCover.word 3 4 5 6 11 10 9 8),.inl ((3,8),(1,12),C8RimCover.word 1 2 3 8 9 10 11 12),.inl ((6,11),(1,12),C8RimCover.word 1 2 3 4 5 6 11 12)]),
  ([(4,13),(2,7),(0,11)],[.inl ((4,13),(2,7),C8RimCover.word 4 5 6 7 2 1 0 13),.inl ((4,13),(0,11),C8RimCover.word 0 1 2 3 4 13 12 11),.inl ((2,7),(0,11),C8RimCover.word 0 1 2 7 8 9 10 11)]),
  ([(0,4),(7,11),(0,10),(3,7)],[.inl ((0,4),(7,11),C8RimCover.word 4 5 6 7 11 12 13 0),.inl ((0,4),(0,10),C8RimCover.word 4 5 6 7 8 9 10 0),.inl ((0,4),(3,7),C8RimCover.word 0 1 2 3 7 6 5 4),.inl ((7,11),(0,10),C8RimCover.word 7 8 9 10 0 13 12 11),.inl ((7,11),(3,7),C8RimCover.word 11 12 13 0 1 2 3 7),.inl ((0,10),(3,7),C8RimCover.word 0 1 2 3 7 8 9 10)]),
  ([(4,9),(1,6),(8,11)],[.inl ((4,9),(1,6),C8RimCover.word 1 2 3 4 9 8 7 6),.inl ((4,9),(8,11),C8RimCover.word 4 5 6 7 8 11 10 9),.inl ((1,6),(8,11),C8RimCover.word 6 7 8 11 12 13 0 1)]),
  ([(0,6),(2,12),(5,9)],[.inl ((0,6),(2,12),C8RimCover.word 2 3 4 5 6 0 13 12),.inl ((0,6),(5,9),C8RimCover.word 5 6 0 13 12 11 10 9),.inl ((2,12),(5,9),C8RimCover.word 2 3 4 5 9 10 11 12)]),
  ([(3,11),(1,5),(9,13)],[.inl ((3,11),(1,5),C8RimCover.word 3 4 5 1 0 13 12 11),.inl ((3,11),(9,13),C8RimCover.word 9 10 11 3 2 1 0 13),.inl ((1,5),(9,13),C8RimCover.word 5 6 7 8 9 13 0 1)]),
  ([(5,13),(6,8),(1,9)],[.inl ((5,13),(6,8),C8RimCover.word 5 6 8 9 10 11 12 13),.inl ((5,13),(1,9),C8RimCover.word 5 6 7 8 9 1 0 13),.inl ((6,8),(1,9),C8RimCover.word 1 2 3 4 5 6 8 9)]),
  ([(2,8),(1,13)],[.inl ((2,8),(1,13),C8RimCover.word 1 2 8 9 10 11 12 13)]),
  ([(4,7)],[]),
  ([(2,13)],[]),
  ([(3,6)],[]),
  ([(10,13)],[]),
  ([(5,8)],[]),
  ([(9,12)],[]),
  ([(2,5)],[]),
  ([(8,12)],[]),
  ([(0,3)],[]),
  ([(7,10)],[]),
]⟩
private theorem check7 : C8AdaptiveRimCover.Checked p7 cover7 35 := by
  constructor <;> decide +kernel

private def p8 : List (Fin 14) := [0,3,10]
private def cover8 : C8AdaptiveRimCover.Plan 14 := ⟨[⟨3,10,(0,2),1,true,false⟩,⟨3,10,(0,4),1,false,false⟩,⟨0,10,(0,5),0,false,true⟩,⟨3,10,(0,8),3,true,true⟩,⟨3,10,(0,12),3,true,false⟩,⟨3,10,(1,3),0,false,false⟩,⟨0,10,(1,6),1,false,true⟩,⟨3,10,(1,7),2,true,true⟩,⟨0,3,(1,11),3,true,true⟩,⟨3,10,(1,13),2,true,false⟩,⟨3,10,(2,6),1,true,true⟩,⟨0,10,(2,7),2,false,true⟩,⟨0,3,(2,10),4,true,true⟩,⟨0,10,(2,13),2,false,false⟩,⟨3,10,(3,5),0,false,true⟩,⟨0,10,(3,8),3,false,true⟩,⟨0,3,(3,9),5,true,false⟩,⟨0,10,(3,12),3,false,false⟩,⟨3,10,(4,6),1,false,true⟩,⟨0,10,(4,9),4,false,true⟩,⟨0,3,(4,10),4,true,false⟩,⟨3,10,(5,7),2,false,true⟩,⟨0,10,(5,10),5,false,false⟩,⟨0,3,(5,11),3,true,false⟩,⟨3,10,(5,13),2,false,false⟩,⟨3,10,(6,8),3,false,true⟩,⟨3,10,(6,12),3,false,false⟩,⟨3,10,(7,9),4,false,true⟩,⟨3,10,(7,11),4,false,false⟩,⟨0,10,(7,12),2,true,true⟩,⟨0,3,(7,13),1,true,false⟩,⟨3,10,(8,10),5,false,false⟩,⟨0,10,(8,11),3,true,true⟩,⟨3,10,(9,13),4,true,true⟩,⟨3,10,(10,12),5,true,false⟩,⟨3,10,(11,13),4,true,false⟩],[
  ([(4,13),(1,10),(7,10)],[.inl ((4,13),(1,10),C8RimCover.word 1 2 3 4 13 12 11 10),.inl ((4,13),(7,10),C8RimCover.word 4 5 6 7 10 11 12 13),.inl ((1,10),(7,10),C8RimCover.word 1 2 3 4 5 6 7 10)]),
  ([(6,11),(0,9),(1,4)],[.inl ((6,11),(0,9),C8RimCover.word 6 7 8 9 0 13 12 11),.inl ((6,11),(1,4),C8RimCover.word 4 5 6 11 12 13 0 1),.inl ((0,9),(1,4),C8RimCover.word 0 1 4 5 6 7 8 9)]),
  ([(8,13),(2,11),(2,5)],[.inl ((8,13),(2,11),C8RimCover.word 8 9 10 11 2 1 0 13),.inl ((8,13),(2,5),C8RimCover.word 5 6 7 8 13 0 1 2),.inl ((2,11),(2,5),C8RimCover.word 5 6 7 8 9 10 11 2)]),
  ([(3,13),(0,10),(6,10),(3,7)],[.inl ((3,13),(0,10),C8RimCover.word 0 1 2 3 13 12 11 10),.inl ((3,13),(6,10),C8RimCover.word 3 4 5 6 10 11 12 13),.inl ((3,13),(3,7),C8RimCover.word 7 8 9 10 11 12 13 3),.inl ((0,10),(6,10),C8RimCover.word 0 1 2 3 4 5 6 10),.inl ((0,10),(3,7),C8RimCover.word 0 1 2 3 7 8 9 10),.inl ((6,10),(3,7),C8RimCover.word 3 4 5 6 10 9 8 7)]),
  ([(0,6),(2,12),(5,9)],[.inl ((0,6),(2,12),C8RimCover.word 2 3 4 5 6 0 13 12),.inl ((0,6),(5,9),C8RimCover.word 5 6 0 13 12 11 10 9),.inl ((2,12),(5,9),C8RimCover.word 2 3 4 5 9 10 11 12)]),
  ([(3,11),(8,12),(1,5)],[.inl ((3,11),(8,12),C8RimCover.word 3 4 5 6 7 8 12 11),.inl ((3,11),(1,5),C8RimCover.word 3 4 5 1 0 13 12 11),.inl ((8,12),(1,5),C8RimCover.word 5 6 7 8 12 13 0 1)]),
  ([(4,12),(2,8),(9,11)],[.inl ((4,12),(2,8),C8RimCover.word 2 3 4 12 11 10 9 8),.inl ((4,12),(9,11),C8RimCover.word 4 5 6 7 8 9 11 12),.inl ((2,8),(9,11),C8RimCover.word 8 9 11 12 13 0 1 2)]),
  ([(2,4),(1,9)],[.inl ((2,4),(1,9),C8RimCover.word 1 2 4 5 6 7 8 9)]),
  ([(0,11)],[]),
  ([(10,13)],[]),
  ([(4,8)],[]),
  ([(9,12)],[]),
  ([(0,3)],[]),
  ([(5,8)],[]),
  ([(6,9)],[]),
  ([(1,12)],[]),
  ([(3,6)],[]),
  ([(4,7)],[]),
]⟩
private theorem check8 : C8AdaptiveRimCover.Checked p8 cover8 35 := by
  constructor <;> decide +kernel

private def p9 : List (Fin 14) := [0,3,12]
private def cover9 : C8AdaptiveRimCover.Plan 14 := ⟨[⟨3,12,(0,6),3,false,false⟩,⟨0,3,(0,8),0,false,false⟩,⟨3,12,(0,10),3,true,true⟩,⟨3,12,(1,5),2,false,false⟩,⟨0,3,(1,7),1,false,false⟩,⟨3,12,(1,9),2,true,true⟩,⟨0,3,(1,11),3,true,true⟩,⟨3,12,(2,4),1,false,false⟩,⟨0,3,(2,6),2,false,false⟩,⟨3,12,(2,8),1,true,true⟩,⟨0,3,(2,10),4,true,true⟩,⟨3,12,(3,7),0,false,true⟩,⟨0,3,(3,9),5,true,false⟩,⟨3,12,(4,8),1,false,true⟩,⟨0,3,(4,10),4,true,false⟩,⟨0,12,(4,13),4,false,false⟩,⟨3,12,(5,9),2,false,true⟩,⟨0,3,(5,11),3,true,false⟩,⟨3,12,(6,10),3,false,true⟩,⟨0,3,(6,12),2,true,false⟩,⟨3,12,(7,11),4,false,true⟩,⟨3,12,(7,13),4,false,false⟩,⟨3,12,(8,12),5,false,false⟩,⟨0,12,(8,13),1,true,true⟩,⟨3,12,(11,13),4,true,true⟩],[
  ([(3,13),(9,13),(2,11)],[.inl ((3,13),(9,13),C8RimCover.word 3 4 5 6 7 8 9 13),.inr ((3,13),(2,11),C8AdaptiveRow.word 0 1 2 11 12 13 3),.inr ((9,13),(2,11),C8AdaptiveRow.word 0 13 9 10 11 2 3)]),
  ([(1,3),(5,13),(10,13)],[.inr ((1,3),(5,13),C8AdaptiveRow.word 0 1 3 4 5 13 12),.inr ((1,3),(10,13),C8AdaptiveRow.word 3 1 0 13 10 11 12),.inr ((5,13),(10,13),C8AdaptiveRow.word 3 4 5 13 10 11 12)]),
  ([(0,2),(2,5),(1,10)],[.inr ((0,2),(2,5),C8AdaptiveRow.word 3 4 5 2 0 13 12),.inr ((0,2),(1,10),C8AdaptiveRow.word 3 2 0 1 10 11 12),.inl ((2,5),(1,10),C8RimCover.word 1 2 5 6 7 8 9 10)]),
  ([(2,12),(1,4),(0,9)],[.inr ((2,12),(1,4),C8AdaptiveRow.word 0 13 12 2 1 4 3),.inr ((2,12),(0,9),C8AdaptiveRow.word 0 9 10 11 12 2 3),.inl ((1,4),(0,9),C8RimCover.word 0 1 4 5 6 7 8 9)]),
  ([(0,4),(2,13),(1,6)],[.inr ((0,4),(2,13),C8AdaptiveRow.word 3 4 0 1 2 13 12),.inr ((0,4),(1,6),C8AdaptiveRow.word 0 4 5 6 1 2 3),.inl ((2,13),(1,6),C8RimCover.word 2 3 4 5 6 1 0 13)]),
  ([(1,13),(0,5),(4,12)],[.inr ((1,13),(0,5),C8AdaptiveRow.word 3 4 5 0 1 13 12),.inr ((1,13),(4,12),C8AdaptiveRow.word 0 13 1 2 3 4 12),.inr ((0,5),(4,12),C8AdaptiveRow.word 3 2 1 0 5 4 12)]),
  ([(6,8),(7,12),(3,11)],[.inr ((6,8),(7,12),C8AdaptiveRow.word 3 4 5 6 8 7 12),.inl ((6,8),(3,11),C8RimCover.word 3 4 5 6 8 9 10 11),.inr ((7,12),(3,11),C8AdaptiveRow.word 3 11 10 9 8 7 12)]),
  ([(0,12),(3,8),(6,11)],[.inr ((0,12),(3,8),C8AdaptiveRow.word 0 12 11 10 9 8 3),.inr ((0,12),(6,11),C8AdaptiveRow.word 0 12 11 6 5 4 3),.inl ((3,8),(6,11),C8RimCover.word 3 4 5 6 11 10 9 8)]),
  ([(1,12),(2,7),(5,10)],[.inl ((1,12),(2,7),C8RimCover.word 1 2 7 8 9 10 11 12),.inl ((1,12),(5,10),C8RimCover.word 1 2 3 4 5 10 11 12),.inl ((2,7),(5,10),C8RimCover.word 2 3 4 5 10 9 8 7)]),
  ([(0,3),(4,9)],[.inl ((0,3),(4,9),C8RimCover.word 3 4 9 10 11 12 13 0)]),
  ([(0,11),(10,12)],[.inr ((0,11),(10,12),C8AdaptiveRow.word 3 2 1 0 11 10 12)]),
  ([(7,9),(3,6)],[.inr ((7,9),(3,6),C8AdaptiveRow.word 3 6 7 9 10 11 12)]),
  ([(8,10),(5,8)],[.inr ((8,10),(5,8),C8AdaptiveRow.word 3 4 5 8 10 11 12)]),
  ([(4,7),(3,12)],[.inl ((4,7),(3,12),C8RimCover.word 3 4 7 8 9 10 11 12)]),
  ([(9,11),(6,9)],[.inr ((9,11),(6,9),C8AdaptiveRow.word 3 4 5 6 9 11 12)]),
  ([(4,6),(7,10)],[.inr ((4,6),(7,10),C8AdaptiveRow.word 3 4 6 7 10 11 12)]),
  ([(3,5),(8,11)],[.inr ((3,5),(8,11),C8AdaptiveRow.word 3 5 6 7 8 11 12)]),
  ([(9,12),(5,7)],[.inr ((9,12),(5,7),C8AdaptiveRow.word 3 4 5 7 8 9 12)]),
]⟩
private theorem check9 : C8AdaptiveRimCover.Checked p9 cover9 35 := by
  constructor <;> decide +kernel

private def p10 : List (Fin 14) := [0,4,7]
private def cover10 : C8AdaptiveRimCover.Plan 14 := ⟨[⟨0,7,(0,2),0,false,true⟩,⟨4,7,(0,6),4,true,true⟩,⟨4,7,(0,8),4,true,false⟩,⟨0,4,(0,9),0,false,false⟩,⟨0,7,(0,12),0,false,false⟩,⟨0,7,(1,3),1,false,true⟩,⟨4,7,(1,5),3,true,true⟩,⟨4,7,(1,9),3,true,false⟩,⟨0,7,(1,11),1,false,false⟩,⟨0,4,(1,12),2,true,true⟩,⟨0,7,(2,4),2,false,true⟩,⟨0,4,(2,7),2,false,false⟩,⟨4,7,(2,10),2,true,false⟩,⟨0,4,(2,11),3,true,true⟩,⟨0,7,(3,5),3,false,true⟩,⟨0,4,(3,6),3,false,false⟩,⟨0,7,(3,9),3,false,false⟩,⟨4,7,(3,11),1,true,false⟩,⟨0,7,(3,13),1,true,true⟩,⟨0,7,(4,6),4,false,true⟩,⟨0,7,(4,8),4,false,false⟩,⟨0,4,(4,9),5,true,false⟩,⟨4,7,(4,12),0,false,false⟩,⟨0,7,(5,7),5,false,false⟩,⟨0,4,(5,10),4,true,false⟩,⟨4,7,(5,11),1,false,false⟩,⟨4,7,(6,10),2,false,false⟩,⟨0,4,(6,11),3,true,false⟩,⟨0,7,(7,9),5,true,false⟩,⟨0,4,(7,12),2,true,false⟩,⟨4,7,(7,13),5,true,false⟩,⟨0,7,(8,10),4,true,false⟩,⟨0,4,(8,13),1,true,false⟩,⟨0,7,(9,11),3,true,false⟩,⟨0,7,(10,12),2,true,false⟩,⟨0,7,(11,13),1,true,false⟩],[
  ([(4,13),(1,10),(7,10)],[.inl ((4,13),(1,10),C8RimCover.word 1 2 3 4 13 12 11 10),.inl ((4,13),(7,10),C8RimCover.word 4 5 6 7 10 11 12 13),.inl ((1,10),(7,10),C8RimCover.word 1 2 3 4 5 6 7 10)]),
  ([(3,7),(0,4),(0,10),(7,11)],[.inl ((3,7),(0,4),C8RimCover.word 0 1 2 3 7 6 5 4),.inl ((3,7),(0,10),C8RimCover.word 0 1 2 3 7 8 9 10),.inl ((3,7),(7,11),C8RimCover.word 11 12 13 0 1 2 3 7),.inl ((0,4),(0,10),C8RimCover.word 4 5 6 7 8 9 10 0),.inl ((0,4),(7,11),C8RimCover.word 4 5 6 7 11 12 13 0),.inl ((0,10),(7,11),C8RimCover.word 7 8 9 10 0 13 12 11)]),
  ([(1,6),(3,12),(9,12)],[.inl ((1,6),(3,12),C8RimCover.word 3 4 5 6 1 0 13 12),.inl ((1,6),(9,12),C8RimCover.word 6 7 8 9 12 13 0 1),.inl ((3,12),(9,12),C8RimCover.word 3 4 5 6 7 8 9 12)]),
  ([(3,8),(0,5),(10,13)],[.inl ((3,8),(0,5),C8RimCover.word 0 1 2 3 8 7 6 5),.inl ((3,8),(10,13),C8RimCover.word 8 9 10 13 0 1 2 3),.inl ((0,5),(10,13),C8RimCover.word 5 6 7 8 9 10 13 0)]),
  ([(1,7),(4,10),(1,13)],[.inl ((1,7),(4,10),C8RimCover.word 1 2 3 4 10 9 8 7),.inl ((1,7),(1,13),C8RimCover.word 7 8 9 10 11 12 13 1),.inl ((4,10),(1,13),C8RimCover.word 1 2 3 4 10 11 12 13)]),
  ([(5,9),(2,12),(2,6),(9,13)],[.inl ((5,9),(2,12),C8RimCover.word 2 3 4 5 9 10 11 12),.inl ((5,9),(2,6),C8RimCover.word 2 3 4 5 9 8 7 6),.inl ((5,9),(9,13),C8RimCover.word 13 0 1 2 3 4 5 9),.inl ((2,12),(2,6),C8RimCover.word 6 7 8 9 10 11 12 2),.inl ((2,12),(9,13),C8RimCover.word 9 10 11 12 2 1 0 13),.inl ((2,6),(9,13),C8RimCover.word 6 7 8 9 13 0 1 2)]),
  ([(5,13),(6,8)],[.inl ((5,13),(6,8),C8RimCover.word 5 6 8 9 10 11 12 13)]),
  ([(6,12),(2,8)],[.inl ((6,12),(2,8),C8RimCover.word 6 7 8 2 1 0 13 12)]),
  ([(6,9)],[]),
  ([(4,7)],[]),
  ([(5,8)],[]),
  ([(8,12)],[]),
  ([(8,11)],[]),
  ([(0,3)],[]),
  ([(2,13)],[]),
  ([(0,11)],[]),
  ([(2,5)],[]),
  ([(1,4)],[]),
]⟩
private theorem check10 : C8AdaptiveRimCover.Checked p10 cover10 35 := by
  constructor <;> decide +kernel

private def p11 : List (Fin 14) := [0,4,9]
private def cover11 : C8AdaptiveRimCover.Plan 14 := ⟨[⟨4,9,(0,4),0,false,false⟩,⟨4,9,(0,8),4,true,true⟩,⟨0,4,(0,9),0,false,false⟩,⟨4,9,(0,10),4,true,false⟩,⟨0,9,(1,5),1,false,true⟩,⟨4,9,(1,7),3,true,true⟩,⟨4,9,(1,11),3,true,false⟩,⟨0,4,(1,12),2,true,true⟩,⟨0,9,(1,13),1,false,false⟩,⟨4,9,(2,6),2,true,true⟩,⟨0,4,(2,7),2,false,false⟩,⟨0,4,(2,11),3,true,true⟩,⟨4,9,(2,12),2,true,false⟩,⟨4,9,(3,5),1,true,true⟩,⟨0,4,(3,6),3,false,false⟩,⟨0,9,(3,7),3,false,true⟩,⟨0,9,(3,11),3,false,false⟩,⟨4,9,(3,13),1,true,false⟩,⟨0,9,(4,8),4,false,true⟩,⟨0,4,(4,9),5,true,false⟩,⟨0,9,(4,10),4,false,false⟩,⟨0,9,(5,9),5,false,false⟩,⟨0,4,(5,10),4,true,false⟩,⟨4,9,(5,13),1,false,false⟩,⟨0,4,(6,11),3,true,false⟩,⟨4,9,(6,12),2,false,false⟩,⟨4,9,(7,11),3,false,false⟩,⟨0,4,(7,12),2,true,false⟩,⟨4,9,(8,10),4,false,false⟩,⟨0,4,(8,13),1,true,false⟩,⟨4,9,(9,13),5,true,false⟩],[
  ([(2,13),(3,12),(0,2),(1,9)],[.inr ((2,13),(3,12),C8AdaptiveRow.word 0 1 2 13 12 3 4),.inr ((2,13),(0,2),C8AdaptiveRow.word 0 2 13 12 11 10 9),.inr ((2,13),(1,9),C8AdaptiveRow.word 4 3 2 13 0 1 9),.inr ((3,12),(0,2),C8AdaptiveRow.word 0 2 3 12 11 10 9),.inr ((3,12),(1,9),C8AdaptiveRow.word 0 13 12 3 2 1 9),.inl ((0,2),(1,9),C8RimCover.word 1 2 0 13 12 11 10 9)]),
  ([(2,5),(1,6),(2,4),(3,9)],[.inr ((2,5),(1,6),C8AdaptiveRow.word 0 1 6 5 2 3 4),.inr ((2,5),(2,4),C8AdaptiveRow.word 4 2 5 6 7 8 9),.inr ((2,5),(3,9),C8AdaptiveRow.word 0 1 2 5 4 3 9),.inr ((1,6),(2,4),C8AdaptiveRow.word 4 2 1 6 7 8 9),.inr ((1,6),(3,9),C8AdaptiveRow.word 0 1 6 5 4 3 9),.inl ((2,4),(3,9),C8RimCover.word 2 3 9 8 7 6 5 4)]),
  ([(5,7),(2,10),(0,3),(7,13)],[.inl ((5,7),(2,10),C8RimCover.word 2 3 4 5 7 8 9 10),.inr ((5,7),(0,3),C8AdaptiveRow.word 0 3 4 5 7 8 9),.inl ((5,7),(7,13),C8RimCover.word 13 0 1 2 3 4 5 7),.inr ((2,10),(0,3),C8AdaptiveRow.word 4 3 0 1 2 10 9),.inl ((2,10),(7,13),C8RimCover.word 7 8 9 10 2 1 0 13),.inr ((0,3),(7,13),C8AdaptiveRow.word 4 3 0 13 7 8 9)]),
  ([(6,8),(2,8),(4,13),(8,11),(0,6)],[.inr ((6,8),(2,8),C8AdaptiveRow.word 0 1 2 8 6 5 4),.inr ((6,8),(4,13),C8AdaptiveRow.word 0 13 4 5 6 8 9),.inr ((6,8),(8,11),C8AdaptiveRow.word 4 5 6 8 11 10 9),.inl ((6,8),(0,6),C8RimCover.word 8 9 10 11 12 13 0 6),.inr ((2,8),(4,13),C8AdaptiveRow.word 0 13 4 3 2 8 9),.inr ((2,8),(8,11),C8AdaptiveRow.word 0 1 2 8 11 10 9),.inr ((2,8),(0,6),C8AdaptiveRow.word 0 6 7 8 2 3 4),.inl ((4,13),(8,11),C8RimCover.word 4 5 6 7 8 11 12 13),.inr ((4,13),(0,6),C8AdaptiveRow.word 4 13 0 6 7 8 9),.inr ((8,11),(0,6),C8AdaptiveRow.word 0 6 7 8 11 10 9)]),
  ([(7,9),(4,12),(3,8),(7,10),(4,7)],[.inl ((7,9),(4,12),C8RimCover.word 4 5 6 7 9 10 11 12),.inr ((7,9),(3,8),C8AdaptiveRow.word 0 1 2 3 8 7 9),.inr ((7,9),(7,10),C8AdaptiveRow.word 0 13 12 11 10 7 9),.inr ((7,9),(4,7),C8AdaptiveRow.word 0 1 2 3 4 7 9),.inr ((4,12),(3,8),C8AdaptiveRow.word 0 13 12 4 3 8 9),.inr ((4,12),(7,10),C8AdaptiveRow.word 4 12 11 10 7 8 9),.inr ((4,12),(4,7),C8AdaptiveRow.word 0 13 12 4 7 8 9),.inl ((3,8),(7,10),C8RimCover.word 3 4 5 6 7 10 9 8),.inr ((3,8),(4,7),C8AdaptiveRow.word 0 1 2 3 8 7 4),.inr ((7,10),(4,7),C8AdaptiveRow.word 0 13 12 11 10 7 4)]),
  ([(9,11),(1,10),(0,5),(0,11)],[.inr ((9,11),(1,10),C8AdaptiveRow.word 4 3 2 1 10 11 9),.inr ((9,11),(0,5),C8AdaptiveRow.word 4 5 0 13 12 11 9),.inr ((9,11),(0,11),C8AdaptiveRow.word 4 3 2 1 0 11 9),.inl ((1,10),(0,5),C8RimCover.word 0 1 10 9 8 7 6 5),.inr ((1,10),(0,11),C8AdaptiveRow.word 0 11 10 1 2 3 4),.inl ((0,5),(0,11),C8RimCover.word 5 6 7 8 9 10 11 0)]),
  ([(11,13),(1,4),(6,10)],[.inr ((11,13),(1,4),C8AdaptiveRow.word 4 1 0 13 11 10 9),.inr ((11,13),(6,10),C8AdaptiveRow.word 0 13 11 10 6 5 4),.inr ((1,4),(6,10),C8AdaptiveRow.word 0 1 4 5 6 10 9)]),
  ([(10,12),(5,11)],[.inl ((10,12),(5,11),C8RimCover.word 5 6 7 8 9 10 12 11)]),
  ([(4,6),(8,12),(6,9)],[.inr ((4,6),(8,12),C8AdaptiveRow.word 0 13 12 8 7 6 4),.inr ((4,6),(6,9),C8AdaptiveRow.word 0 1 2 3 4 6 9),.inr ((8,12),(6,9),C8AdaptiveRow.word 0 13 12 8 7 6 9)]),
  ([(0,12),(9,12)],[.inr ((0,12),(9,12),C8AdaptiveRow.word 4 3 2 1 0 12 9)]),
  ([(1,3),(5,8),(10,13)],[.inr ((1,3),(5,8),C8AdaptiveRow.word 0 1 3 4 5 8 9),.inr ((1,3),(10,13),C8AdaptiveRow.word 4 3 1 0 13 10 9),.inr ((5,8),(10,13),C8AdaptiveRow.word 0 13 10 9 8 5 4)]),
]⟩
private theorem check11 : C8AdaptiveRimCover.Checked p11 cover11 35 := by
  constructor <;> decide +kernel

private def p12 : List (Fin 14) := [0,4,11]
private def cover12 : C8AdaptiveRimCover.Plan 14 := ⟨[⟨4,11,(0,2),2,true,false⟩,⟨4,11,(0,6),2,false,false⟩,⟨0,4,(0,9),0,false,false⟩,⟨4,11,(0,10),4,true,true⟩,⟨4,11,(0,12),4,true,false⟩,⟨4,11,(1,3),1,true,false⟩,⟨4,11,(1,5),1,false,false⟩,⟨0,11,(1,7),1,false,true⟩,⟨4,11,(1,9),3,true,true⟩,⟨0,4,(1,12),2,true,true⟩,⟨4,11,(1,13),3,true,false⟩,⟨4,11,(2,4),0,false,false⟩,⟨0,4,(2,7),2,false,false⟩,⟨4,11,(2,8),2,true,true⟩,⟨0,4,(2,11),3,true,true⟩,⟨0,4,(3,6),3,false,false⟩,⟨4,11,(3,7),1,true,true⟩,⟨0,11,(3,9),3,false,true⟩,⟨0,11,(3,13),3,false,false⟩,⟨4,11,(4,6),0,false,true⟩,⟨0,4,(4,9),5,true,false⟩,⟨0,11,(4,10),4,false,true⟩,⟨0,11,(4,12),4,false,false⟩,⟨4,11,(5,7),1,false,true⟩,⟨0,4,(5,10),4,true,false⟩,⟨0,11,(5,11),5,false,false⟩,⟨4,11,(6,8),2,false,true⟩,⟨0,4,(6,11),3,true,false⟩,⟨4,11,(7,9),3,false,true⟩,⟨0,4,(7,12),2,true,false⟩,⟨4,11,(7,13),3,false,false⟩,⟨4,11,(8,10),4,false,true⟩,⟨4,11,(8,12),4,false,false⟩,⟨0,4,(8,13),1,true,false⟩,⟨4,11,(9,11),5,false,false⟩,⟨4,11,(11,13),5,true,false⟩],[
  ([(4,13),(1,10),(7,10)],[.inl ((4,13),(1,10),C8RimCover.word 1 2 3 4 13 12 11 10),.inl ((4,13),(7,10),C8RimCover.word 4 5 6 7 10 11 12 13),.inl ((1,10),(7,10),C8RimCover.word 1 2 3 4 5 6 7 10)]),
  ([(3,8),(0,5),(8,11)],[.inl ((3,8),(0,5),C8RimCover.word 0 1 2 3 8 7 6 5),.inl ((3,8),(8,11),C8RimCover.word 11 12 13 0 1 2 3 8),.inl ((0,5),(8,11),C8RimCover.word 5 6 7 8 11 12 13 0)]),
  ([(1,11),(4,8),(7,11),(0,4)],[.inl ((1,11),(4,8),C8RimCover.word 1 2 3 4 8 9 10 11),.inl ((1,11),(7,11),C8RimCover.word 1 2 3 4 5 6 7 11),.inl ((1,11),(0,4),C8RimCover.word 1 2 3 4 0 13 12 11),.inl ((4,8),(7,11),C8RimCover.word 4 5 6 7 11 10 9 8),.inl ((4,8),(0,4),C8RimCover.word 8 9 10 11 12 13 0 4),.inl ((7,11),(0,4),C8RimCover.word 4 5 6 7 11 12 13 0)]),
  ([(3,12),(1,6),(5,8)],[.inl ((3,12),(1,6),C8RimCover.word 3 4 5 6 1 0 13 12),.inl ((3,12),(5,8),C8RimCover.word 3 4 5 8 9 10 11 12),.inl ((1,6),(5,8),C8RimCover.word 1 2 3 4 5 8 7 6)]),
  ([(9,13),(2,6),(2,12),(5,9)],[.inl ((9,13),(2,6),C8RimCover.word 6 7 8 9 13 0 1 2),.inl ((9,13),(2,12),C8RimCover.word 9 10 11 12 2 1 0 13),.inl ((9,13),(5,9),C8RimCover.word 13 0 1 2 3 4 5 9),.inl ((2,6),(2,12),C8RimCover.word 6 7 8 9 10 11 12 2),.inl ((2,6),(5,9),C8RimCover.word 2 3 4 5 9 8 7 6),.inl ((2,12),(5,9),C8RimCover.word 2 3 4 5 9 10 11 12)]),
  ([(3,5),(3,11),(0,8)],[.inl ((3,5),(3,11),C8RimCover.word 5 6 7 8 9 10 11 3),.inl ((3,5),(0,8),C8RimCover.word 0 1 2 3 5 6 7 8),.inl ((3,11),(0,8),C8RimCover.word 0 1 2 3 11 10 9 8)]),
  ([(5,13),(10,12)],[.inl ((5,13),(10,12),C8RimCover.word 5 6 7 8 9 10 12 13)]),
  ([(6,12),(2,10)],[.inl ((6,12),(2,10),C8RimCover.word 2 3 4 5 6 12 11 10)]),
  ([(6,9)],[]),
  ([(2,13)],[]),
  ([(4,7)],[]),
  ([(9,12)],[]),
  ([(6,10)],[]),
  ([(1,4)],[]),
  ([(10,13)],[]),
  ([(0,11)],[]),
  ([(2,5)],[]),
  ([(0,3)],[]),
]⟩
private theorem check12 : C8AdaptiveRimCover.Checked p12 cover12 35 := by
  constructor <;> decide +kernel

private def p13 : List (Fin 14) := [0,5,7]
private def cover13 : C8AdaptiveRimCover.Plan 14 := ⟨[⟨0,7,(0,2),0,false,true⟩,⟨0,5,(0,10),0,false,false⟩,⟨0,7,(0,12),0,false,false⟩,⟨0,7,(1,3),1,false,true⟩,⟨5,7,(1,6),4,true,true⟩,⟨0,5,(1,9),1,false,false⟩,⟨0,7,(1,11),1,false,false⟩,⟨0,5,(1,13),1,true,true⟩,⟨0,7,(2,4),2,false,true⟩,⟨0,5,(2,8),2,false,false⟩,⟨0,7,(2,10),2,false,false⟩,⟨0,5,(2,12),2,true,true⟩,⟨0,7,(3,5),3,false,true⟩,⟨0,5,(3,7),3,false,false⟩,⟨0,7,(3,9),3,false,false⟩,⟨0,5,(3,11),3,true,true⟩,⟨0,7,(3,13),1,true,true⟩,⟨0,7,(4,6),4,false,true⟩,⟨0,7,(4,8),4,false,false⟩,⟨0,5,(4,10),4,true,true⟩,⟨0,7,(4,12),2,true,true⟩,⟨0,7,(5,7),5,false,false⟩,⟨0,5,(5,9),5,true,false⟩,⟨0,7,(5,11),3,true,true⟩,⟨0,7,(6,10),4,true,true⟩,⟨5,7,(6,11),1,false,false⟩,⟨0,7,(7,9),5,true,false⟩,⟨0,5,(7,11),3,true,false⟩,⟨0,7,(8,10),4,true,false⟩,⟨0,5,(8,12),2,true,false⟩,⟨0,7,(9,11),3,true,false⟩,⟨0,5,(9,13),1,true,false⟩,⟨0,7,(10,12),2,true,false⟩,⟨0,7,(11,13),1,true,false⟩],[
  ([(0,6),(6,8),(3,8)],[.inl ((0,6),(6,8),C8RimCover.word 8 9 10 11 12 13 0 6),.inr ((0,6),(3,8),C8AdaptiveRow.word 0 6 5 4 3 8 7),.inr ((6,8),(3,8),C8AdaptiveRow.word 0 1 2 3 8 6 5)]),
  ([(10,13),(2,7),(4,13)],[.inl ((10,13),(2,7),C8RimCover.word 7 8 9 10 13 0 1 2),.inl ((10,13),(4,13),C8RimCover.word 4 5 6 7 8 9 10 13),.inl ((2,7),(4,13),C8RimCover.word 4 5 6 7 2 1 0 13)]),
  ([(9,12),(0,5),(4,9)],[.inl ((9,12),(0,5),C8RimCover.word 5 6 7 8 9 12 13 0),.inl ((9,12),(4,9),C8RimCover.word 12 13 0 1 2 3 4 9),.inl ((0,5),(4,9),C8RimCover.word 4 5 0 13 12 11 10 9)]),
  ([(8,11),(6,9),(2,11)],[.inr ((8,11),(6,9),C8AdaptiveRow.word 5 6 9 10 11 8 7),.inl ((8,11),(2,11),C8RimCover.word 2 3 4 5 6 7 8 11),.inl ((6,9),(2,11),C8RimCover.word 2 3 4 5 6 9 10 11)]),
  ([(0,4),(2,5),(5,10)],[.inr ((0,4),(2,5),C8AdaptiveRow.word 0 4 3 2 5 6 7),.inr ((0,4),(5,10),C8AdaptiveRow.word 0 4 5 10 9 8 7),.inl ((2,5),(5,10),C8RimCover.word 10 11 12 13 0 1 2 5)]),
  ([(0,11),(5,13)],[.inr ((0,11),(5,13),C8AdaptiveRow.word 0 11 12 13 5 6 7)]),
  ([(7,10),(3,12),(0,9)],[.inl ((7,10),(3,12),C8RimCover.word 3 4 5 6 7 10 11 12),.inl ((7,10),(0,9),C8RimCover.word 7 8 9 0 13 12 11 10),.inl ((3,12),(0,9),C8RimCover.word 0 1 2 3 12 11 10 9)]),
  ([(0,8),(3,6),(6,12)],[.inr ((0,8),(3,6),C8AdaptiveRow.word 0 8 7 6 3 4 5),.inr ((0,8),(6,12),C8AdaptiveRow.word 5 6 12 13 0 8 7),.inr ((3,6),(6,12),C8AdaptiveRow.word 0 13 12 6 3 4 5)]),
  ([(1,4),(7,12),(1,10)],[.inl ((1,4),(7,12),C8RimCover.word 4 5 6 7 12 13 0 1),.inl ((1,4),(1,10),C8RimCover.word 4 5 6 7 8 9 10 1),.inl ((7,12),(1,10),C8RimCover.word 7 8 9 10 1 0 13 12)]),
  ([(5,8),(8,13)],[.inl ((5,8),(8,13),C8RimCover.word 13 0 1 2 3 4 5 8)]),
  ([(4,7),(2,6)],[.inr ((4,7),(2,6),C8AdaptiveRow.word 0 1 2 6 5 4 7)]),
  ([(0,3),(1,5)],[.inr ((0,3),(1,5),C8AdaptiveRow.word 0 3 2 1 5 6 7)]),
  ([(2,13),(7,13)],[.inr ((2,13),(7,13),C8AdaptiveRow.word 0 1 2 13 7 6 5)]),
  ([(1,12),(1,7)],[.inr ((1,12),(1,7),C8AdaptiveRow.word 0 13 12 1 7 6 5)]),
]⟩
private theorem check13 : C8AdaptiveRimCover.Checked p13 cover13 35 := by
  constructor <;> decide +kernel

private def p14 : List (Fin 14) := [0,5,9]
private def cover14 : C8AdaptiveRimCover.Plan 14 := ⟨[⟨0,9,(0,4),0,false,true⟩,⟨5,9,(0,5),0,false,false⟩,⟨5,9,(0,9),5,true,false⟩,⟨0,5,(0,10),0,false,false⟩,⟨0,9,(1,5),1,false,true⟩,⟨0,5,(1,9),1,false,false⟩,⟨5,9,(1,10),4,true,false⟩,⟨0,9,(1,13),1,false,false⟩,⟨0,9,(2,6),2,false,true⟩,⟨5,9,(2,7),3,true,true⟩,⟨0,5,(2,8),2,false,false⟩,⟨5,9,(2,11),3,true,false⟩,⟨0,9,(2,12),2,false,false⟩,⟨5,9,(3,6),2,true,true⟩,⟨0,9,(3,7),3,false,true⟩,⟨0,9,(3,11),3,false,false⟩,⟨5,9,(3,12),2,true,false⟩,⟨0,5,(4,6),4,false,false⟩,⟨0,9,(4,8),4,false,true⟩,⟨0,9,(4,10),4,false,false⟩,⟨5,9,(4,13),1,true,false⟩,⟨0,9,(5,9),5,false,false⟩,⟨0,9,(5,13),1,true,true⟩,⟨0,5,(6,10),4,true,false⟩,⟨0,9,(6,12),2,true,true⟩,⟨0,9,(7,11),3,true,true⟩,⟨5,9,(7,12),2,false,false⟩,⟨0,9,(8,10),4,true,true⟩,⟨5,9,(8,11),3,false,false⟩,⟨0,5,(8,12),2,true,false⟩,⟨0,5,(9,13),1,true,false⟩],[
  ([(7,10),(6,11),(5,7),(0,8)],[.inr ((7,10),(6,11),C8AdaptiveRow.word 5 6 11 10 7 8 9),.inr ((7,10),(5,7),C8AdaptiveRow.word 0 13 12 11 10 7 5),.inr ((7,10),(0,8),C8AdaptiveRow.word 0 8 9 10 7 6 5),.inr ((6,11),(5,7),C8AdaptiveRow.word 0 13 12 11 6 7 5),.inr ((6,11),(0,8),C8AdaptiveRow.word 0 8 9 10 11 6 5),.inl ((5,7),(0,8),C8RimCover.word 0 1 2 3 4 5 7 8)]),
  ([(4,7),(3,8),(7,9),(0,6)],[.inr ((4,7),(3,8),C8AdaptiveRow.word 5 6 7 4 3 8 9),.inr ((4,7),(7,9),C8AdaptiveRow.word 0 1 2 3 4 7 9),.inr ((4,7),(0,6),C8AdaptiveRow.word 0 6 5 4 7 8 9),.inr ((3,8),(7,9),C8AdaptiveRow.word 0 1 2 3 8 7 9),.inr ((3,8),(0,6),C8AdaptiveRow.word 0 6 5 4 3 8 9),.inl ((7,9),(0,6),C8RimCover.word 6 7 9 10 11 12 13 0)]),
  ([(2,4),(7,13),(3,9),(1,12),(5,10)],[.inl ((2,4),(7,13),C8RimCover.word 4 5 6 7 13 0 1 2),.inl ((2,4),(3,9),C8RimCover.word 2 3 9 8 7 6 5 4),.inr ((2,4),(1,12),C8AdaptiveRow.word 0 13 12 1 2 4 5),.inr ((2,4),(5,10),C8AdaptiveRow.word 0 1 2 4 5 10 9),.inl ((7,13),(3,9),C8RimCover.word 7 8 9 3 2 1 0 13),.inr ((7,13),(1,12),C8AdaptiveRow.word 0 1 12 13 7 8 9),.inr ((7,13),(5,10),C8AdaptiveRow.word 0 13 7 8 9 10 5),.inr ((3,9),(1,12),C8AdaptiveRow.word 0 13 12 1 2 3 9),.inr ((3,9),(5,10),C8AdaptiveRow.word 0 1 2 3 9 10 5),.inl ((1,12),(5,10),C8RimCover.word 1 2 3 4 5 10 11 12)]),
  ([(1,3),(1,7),(6,9),(5,11)],[.inr ((1,3),(1,7),C8AdaptiveRow.word 5 4 3 1 7 8 9),.inr ((1,3),(6,9),C8AdaptiveRow.word 0 1 3 4 5 6 9),.inl ((1,3),(5,11),C8RimCover.word 3 4 5 11 12 13 0 1),.inr ((1,7),(6,9),C8AdaptiveRow.word 0 1 7 8 9 6 5),.inl ((1,7),(5,11),C8RimCover.word 5 6 7 1 0 13 12 11),.inr ((6,9),(5,11),C8AdaptiveRow.word 0 13 12 11 5 6 9)]),
  ([(0,2),(1,6),(2,5),(2,13)],[.inr ((0,2),(1,6),C8AdaptiveRow.word 0 2 1 6 7 8 9),.inr ((0,2),(2,5),C8AdaptiveRow.word 0 2 5 6 7 8 9),.inr ((0,2),(2,13),C8AdaptiveRow.word 0 2 13 12 11 10 9),.inr ((1,6),(2,5),C8AdaptiveRow.word 5 2 1 6 7 8 9),.inl ((1,6),(2,13),C8RimCover.word 2 3 4 5 6 1 0 13),.inr ((2,5),(2,13),C8AdaptiveRow.word 5 2 13 12 11 10 9)]),
  ([(11,13),(5,8),(4,12)],[.inr ((11,13),(5,8),C8AdaptiveRow.word 0 13 11 10 9 8 5),.inl ((11,13),(4,12),C8RimCover.word 11 12 4 3 2 1 0 13),.inr ((5,8),(4,12),C8AdaptiveRow.word 0 13 12 4 5 8 9)]),
  ([(10,12),(4,9)],[.inr ((10,12),(4,9),C8AdaptiveRow.word 0 13 12 10 9 4 5)]),
  ([(0,12),(8,13),(9,12)],[.inr ((0,12),(8,13),C8AdaptiveRow.word 0 12 13 8 7 6 5),.inr ((0,12),(9,12),C8AdaptiveRow.word 0 12 9 8 7 6 5),.inr ((8,13),(9,12),C8AdaptiveRow.word 5 6 7 8 13 12 9)]),
  ([(9,11),(0,11),(3,13)],[.inr ((9,11),(0,11),C8AdaptiveRow.word 0 11 9 8 7 6 5),.inr ((9,11),(3,13),C8AdaptiveRow.word 5 4 3 13 12 11 9),.inr ((0,11),(3,13),C8AdaptiveRow.word 0 11 12 13 3 4 5)]),
  ([(3,5),(0,3),(1,11)],[.inr ((3,5),(0,3),C8AdaptiveRow.word 0 3 5 6 7 8 9),.inr ((3,5),(1,11),C8AdaptiveRow.word 5 3 2 1 11 10 9),.inr ((0,3),(1,11),C8AdaptiveRow.word 0 3 2 1 11 10 9)]),
  ([(6,8),(1,4),(10,13),(2,10)],[.inr ((6,8),(1,4),C8AdaptiveRow.word 0 1 4 5 6 8 9),.inr ((6,8),(10,13),C8AdaptiveRow.word 0 13 10 9 8 6 5),.inl ((6,8),(2,10),C8RimCover.word 2 3 4 5 6 8 9 10),.inr ((1,4),(10,13),C8AdaptiveRow.word 5 4 1 0 13 10 9),.inr ((1,4),(2,10),C8AdaptiveRow.word 0 1 4 3 2 10 9),.inr ((10,13),(2,10),C8AdaptiveRow.word 0 13 10 2 3 4 5)]),
]⟩
private theorem check14 : C8AdaptiveRimCover.Checked p14 cover14 35 := by
  constructor <;> decide +kernel

private def p15 : List (Fin 14) := [0,5,10]
private def cover15 : C8AdaptiveRimCover.Plan 14 := ⟨[⟨5,10,(0,4),1,true,false⟩,⟨0,10,(0,5),0,false,true⟩,⟨5,10,(0,6),1,false,false⟩,⟨5,10,(0,10),5,true,false⟩,⟨5,10,(1,5),0,false,false⟩,⟨0,10,(1,6),1,false,true⟩,⟨5,10,(1,9),4,true,true⟩,⟨5,10,(1,11),4,true,false⟩,⟨0,5,(1,13),1,true,true⟩,⟨0,10,(2,7),2,false,true⟩,⟨5,10,(2,8),3,true,true⟩,⟨5,10,(2,12),3,true,false⟩,⟨0,10,(2,13),2,false,false⟩,⟨5,10,(3,7),2,true,true⟩,⟨0,10,(3,8),3,false,true⟩,⟨0,5,(3,11),3,true,true⟩,⟨0,10,(3,12),3,false,false⟩,⟨5,10,(3,13),2,true,false⟩,⟨5,10,(4,6),1,true,true⟩,⟨0,10,(4,9),4,false,true⟩,⟨0,5,(4,10),4,true,true⟩,⟨0,5,(5,9),5,true,false⟩,⟨0,10,(5,10),5,false,false⟩,⟨0,5,(6,10),4,true,false⟩,⟨0,5,(7,11),3,true,false⟩,⟨0,10,(7,12),2,true,true⟩,⟨5,10,(7,13),2,false,false⟩,⟨0,10,(8,11),3,true,true⟩,⟨5,10,(8,12),3,false,false⟩,⟨5,10,(9,11),4,false,false⟩,⟨0,5,(9,13),1,true,false⟩],[
  ([(9,12),(8,13),(10,12),(3,9)],[.inr ((9,12),(8,13),C8AdaptiveRow.word 0 13 8 9 12 11 10),.inr ((9,12),(10,12),C8AdaptiveRow.word 5 6 7 8 9 12 10),.inr ((9,12),(3,9),C8AdaptiveRow.word 0 13 12 9 3 4 5),.inr ((8,13),(10,12),C8AdaptiveRow.word 5 6 7 8 13 12 10),.inr ((8,13),(3,9),C8AdaptiveRow.word 0 13 8 9 3 4 5),.inl ((10,12),(3,9),C8RimCover.word 9 10 12 13 0 1 2 3)]),
  ([(1,12),(2,11),(0,12),(5,13)],[.inr ((1,12),(2,11),C8AdaptiveRow.word 0 13 12 1 2 11 10),.inr ((1,12),(0,12),C8AdaptiveRow.word 0 12 1 2 3 4 5),.inr ((1,12),(5,13),C8AdaptiveRow.word 5 13 0 1 12 11 10),.inr ((2,11),(0,12),C8AdaptiveRow.word 0 12 11 2 3 4 5),.inr ((2,11),(5,13),C8AdaptiveRow.word 0 1 2 11 12 13 5),.inl ((0,12),(5,13),C8RimCover.word 0 1 2 3 4 5 13 12)]),
  ([(11,13),(1,7),(6,9),(1,4)],[.inl ((11,13),(1,7),C8RimCover.word 7 8 9 10 11 13 0 1),.inr ((11,13),(6,9),C8AdaptiveRow.word 0 13 11 10 9 6 5),.inr ((11,13),(1,4),C8AdaptiveRow.word 5 4 1 0 13 11 10),.inr ((1,7),(6,9),C8AdaptiveRow.word 0 1 7 8 9 6 5),.inr ((1,7),(1,4),C8AdaptiveRow.word 5 4 1 7 8 9 10),.inr ((6,9),(1,4),C8AdaptiveRow.word 0 1 4 5 6 9 10)]),
  ([(7,9),(4,12),(0,8),(1,10),(3,6)],[.inl ((7,9),(4,12),C8RimCover.word 4 5 6 7 9 10 11 12),.inl ((7,9),(0,8),C8RimCover.word 7 8 0 13 12 11 10 9),.inr ((7,9),(1,10),C8AdaptiveRow.word 0 1 10 9 7 6 5),.inr ((7,9),(3,6),C8AdaptiveRow.word 5 4 3 6 7 9 10),.inl ((4,12),(0,8),C8RimCover.word 4 5 6 7 8 0 13 12),.inr ((4,12),(1,10),C8AdaptiveRow.word 0 1 10 11 12 4 5),.inr ((4,12),(3,6),C8AdaptiveRow.word 0 13 12 4 3 6 5),.inr ((0,8),(1,10),C8AdaptiveRow.word 5 6 7 8 0 1 10),.inr ((0,8),(3,6),C8AdaptiveRow.word 0 8 7 6 3 4 5),.inl ((1,10),(3,6),C8RimCover.word 1 2 3 6 7 8 9 10)]),
  ([(6,8),(6,12),(2,10),(0,11)],[.inr ((6,8),(6,12),C8AdaptiveRow.word 0 13 12 6 8 9 10),.inl ((6,8),(2,10),C8RimCover.word 2 3 4 5 6 8 9 10),.inr ((6,8),(0,11),C8AdaptiveRow.word 0 11 10 9 8 6 5),.inl ((6,12),(2,10),C8RimCover.word 2 3 4 5 6 12 11 10),.inr ((6,12),(0,11),C8AdaptiveRow.word 5 6 12 13 0 11 10),.inr ((2,10),(0,11),C8AdaptiveRow.word 0 11 10 2 3 4 5)]),
  ([(5,7),(6,11),(4,7),(7,10)],[.inr ((5,7),(6,11),C8AdaptiveRow.word 0 13 12 11 6 7 5),.inr ((5,7),(4,7),C8AdaptiveRow.word 0 1 2 3 4 7 5),.inr ((5,7),(7,10),C8AdaptiveRow.word 0 13 12 11 10 7 5),.inl ((6,11),(4,7),C8RimCover.word 4 5 6 11 10 9 8 7),.inr ((6,11),(7,10),C8AdaptiveRow.word 0 13 12 11 6 7 10),.inr ((4,7),(7,10),C8AdaptiveRow.word 0 1 2 3 4 7 10)]),
  ([(1,3),(10,13),(4,8)],[.inr ((1,3),(10,13),C8AdaptiveRow.word 5 4 3 1 0 13 10),.inr ((1,3),(4,8),C8AdaptiveRow.word 0 1 3 4 8 9 10),.inr ((10,13),(4,8),C8AdaptiveRow.word 0 13 10 9 8 4 5)]),
  ([(2,4),(0,9),(5,11)],[.inr ((2,4),(0,9),C8AdaptiveRow.word 5 4 2 1 0 9 10),.inl ((2,4),(5,11),C8RimCover.word 4 5 11 12 13 0 1 2),.inr ((0,9),(5,11),C8AdaptiveRow.word 5 11 12 13 0 9 10)]),
  ([(8,10),(2,6),(5,8)],[.inr ((8,10),(2,6),C8AdaptiveRow.word 0 1 2 6 7 8 10),.inr ((8,10),(5,8),C8AdaptiveRow.word 0 13 12 11 10 8 5),.inr ((2,6),(5,8),C8AdaptiveRow.word 0 1 2 6 7 8 5)]),
  ([(0,2),(2,5)],[.inr ((0,2),(2,5),C8AdaptiveRow.word 5 2 0 13 12 11 10)]),
  ([(4,13),(3,5),(0,3)],[.inr ((4,13),(3,5),C8AdaptiveRow.word 5 3 4 13 12 11 10),.inr ((4,13),(0,3),C8AdaptiveRow.word 0 3 4 13 12 11 10),.inr ((3,5),(0,3),C8AdaptiveRow.word 5 3 0 13 12 11 10)]),
]⟩
private theorem check15 : C8AdaptiveRimCover.Checked p15 cover15 35 := by
  constructor <;> decide +kernel

private def p16 : List (Fin 14) := [0,5,12]
private def cover16 : C8AdaptiveRimCover.Plan 14 := ⟨[⟨5,12,(0,2),3,true,false⟩,⟨5,12,(0,8),3,false,false⟩,⟨0,5,(0,10),0,false,false⟩,⟨5,12,(0,12),5,true,false⟩,⟨5,12,(1,3),2,true,false⟩,⟨5,12,(1,7),2,false,false⟩,⟨0,5,(1,9),1,false,false⟩,⟨5,12,(1,11),4,true,true⟩,⟨5,12,(1,13),4,true,false⟩,⟨5,12,(2,4),1,true,false⟩,⟨5,12,(2,6),1,false,false⟩,⟨0,5,(2,8),2,false,false⟩,⟨5,12,(2,10),3,true,true⟩,⟨0,5,(2,12),2,true,true⟩,⟨5,12,(3,5),0,false,false⟩,⟨0,5,(3,7),3,false,false⟩,⟨5,12,(3,9),2,true,true⟩,⟨0,5,(3,11),3,true,true⟩,⟨0,5,(4,6),4,false,false⟩,⟨5,12,(4,8),1,true,true⟩,⟨0,5,(4,10),4,true,true⟩,⟨0,12,(4,13),4,false,false⟩,⟨5,12,(5,7),0,false,true⟩,⟨0,5,(5,9),5,true,false⟩,⟨5,12,(6,8),1,false,true⟩,⟨0,5,(6,10),4,true,false⟩,⟨5,12,(7,9),2,false,true⟩,⟨0,5,(7,11),3,true,false⟩,⟨5,12,(8,10),3,false,true⟩,⟨0,5,(8,12),2,true,false⟩,⟨0,12,(8,13),1,true,true⟩,⟨5,12,(9,11),4,false,true⟩,⟨5,12,(9,13),4,false,false⟩,⟨5,12,(10,12),5,false,false⟩],[
  ([(2,11),(11,13),(1,6),(5,8),(6,12)],[.inr ((2,11),(11,13),C8AdaptiveRow.word 0 13 11 2 3 4 5),.inl ((2,11),(1,6),C8RimCover.word 1 2 11 10 9 8 7 6),.inl ((2,11),(5,8),C8RimCover.word 2 3 4 5 8 9 10 11),.inr ((2,11),(6,12),C8AdaptiveRow.word 0 1 2 11 12 6 5),.inr ((11,13),(1,6),C8AdaptiveRow.word 5 6 1 0 13 11 12),.inr ((11,13),(5,8),C8AdaptiveRow.word 0 13 11 10 9 8 5),.inl ((11,13),(6,12),C8RimCover.word 6 7 8 9 10 11 13 12),.inl ((1,6),(5,8),C8RimCover.word 1 2 3 4 5 8 7 6),.inr ((1,6),(6,12),C8AdaptiveRow.word 5 4 3 2 1 6 12),.inr ((5,8),(6,12),C8AdaptiveRow.word 0 13 12 6 7 8 5)]),
  ([(1,10),(2,13),(1,4),(6,11)],[.inr ((1,10),(2,13),C8AdaptiveRow.word 0 13 2 1 10 11 12),.inl ((1,10),(1,4),C8RimCover.word 4 5 6 7 8 9 10 1),.inl ((1,10),(6,11),C8RimCover.word 1 2 3 4 5 6 11 10),.inr ((2,13),(1,4),C8AdaptiveRow.word 0 1 4 3 2 13 12),.inl ((2,13),(6,11),C8RimCover.word 2 3 4 5 6 11 12 13),.inl ((1,4),(6,11),C8RimCover.word 4 5 6 11 12 13 0 1)]),
  ([(3,12),(0,9),(4,12),(2,5)],[.inl ((3,12),(0,9),C8RimCover.word 0 1 2 3 12 11 10 9),.inr ((3,12),(4,12),C8AdaptiveRow.word 0 1 2 3 12 4 5),.inl ((3,12),(2,5),C8RimCover.word 3 4 5 2 1 0 13 12),.inr ((0,9),(4,12),C8AdaptiveRow.word 0 9 10 11 12 4 5),.inl ((0,9),(2,5),C8RimCover.word 0 1 2 5 6 7 8 9),.inr ((4,12),(2,5),C8AdaptiveRow.word 0 13 12 4 3 2 5)]),
  ([(2,7),(5,10),(7,13),(1,12)],[.inl ((2,7),(5,10),C8RimCover.word 2 3 4 5 10 9 8 7),.inr ((2,7),(7,13),C8AdaptiveRow.word 0 13 7 2 3 4 5),.inl ((2,7),(1,12),C8RimCover.word 1 2 7 8 9 10 11 12),.inr ((5,10),(7,13),C8AdaptiveRow.word 0 13 7 8 9 10 5),.inl ((5,10),(1,12),C8RimCover.word 1 2 3 4 5 10 11 12),.inr ((7,13),(1,12),C8AdaptiveRow.word 0 1 12 13 7 6 5)]),
  ([(3,8),(10,13),(3,13),(0,6)],[.inl ((3,8),(10,13),C8RimCover.word 8 9 10 13 0 1 2 3),.inr ((3,8),(3,13),C8AdaptiveRow.word 0 13 3 8 7 6 5),.inr ((3,8),(0,6),C8AdaptiveRow.word 0 6 7 8 3 4 5),.inr ((10,13),(3,13),C8AdaptiveRow.word 5 4 3 13 10 11 12),.inr ((10,13),(0,6),C8AdaptiveRow.word 5 6 0 13 10 11 12),.inr ((3,13),(0,6),C8AdaptiveRow.word 0 6 5 4 3 13 12)]),
  ([(4,9),(0,5),(0,11)],[.inl ((4,9),(0,5),C8RimCover.word 4 5 0 13 12 11 10 9),.inl ((4,9),(0,11),C8RimCover.word 0 1 2 3 4 9 10 11),.inl ((0,5),(0,11),C8RimCover.word 5 6 7 8 9 10 11 0)]),
  ([(7,12),(3,6)],[.inl ((7,12),(3,6),C8RimCover.word 6 7 12 13 0 1 2 3)]),
  ([(5,11),(9,12)],[.inr ((5,11),(9,12),C8AdaptiveRow.word 0 13 12 9 10 11 5)]),
  ([(0,3),(1,5)],[.inr ((0,3),(1,5),C8AdaptiveRow.word 5 1 2 3 0 13 12)]),
  ([(0,4),(4,7)],[.inr ((0,4),(4,7),C8AdaptiveRow.word 5 6 7 4 0 13 12)]),
  ([(5,13)],[]),
  ([(6,9)],[]),
  ([(8,11)],[]),
  ([(7,10)],[]),
]⟩
private theorem check16 : C8AdaptiveRimCover.Checked p16 cover16 35 := by
  constructor <;> decide +kernel

private def p17 : List (Fin 14) := [0,7,9]
private def cover17 : C8AdaptiveRimCover.Plan 14 := ⟨[⟨0,7,(0,2),0,false,true⟩,⟨0,9,(0,4),0,false,true⟩,⟨0,7,(0,12),0,false,false⟩,⟨0,7,(1,3),1,false,true⟩,⟨0,9,(1,5),1,false,true⟩,⟨0,7,(1,11),1,false,false⟩,⟨0,9,(1,13),1,false,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨0,9,(2,6),2,false,true⟩,⟨0,7,(2,10),2,false,false⟩,⟨0,9,(2,12),2,false,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨0,9,(3,7),3,false,true⟩,⟨7,9,(3,8),4,true,true⟩,⟨0,7,(3,9),3,false,false⟩,⟨0,9,(3,11),3,false,false⟩,⟨0,7,(3,13),1,true,true⟩,⟨0,7,(4,6),4,false,true⟩,⟨0,9,(4,8),4,false,true⟩,⟨0,9,(4,10),4,false,false⟩,⟨0,7,(4,12),2,true,true⟩,⟨0,7,(5,7),5,false,false⟩,⟨0,9,(5,9),5,false,false⟩,⟨0,7,(5,11),3,true,true⟩,⟨0,9,(5,13),1,true,true⟩,⟨0,7,(6,10),4,true,true⟩,⟨0,9,(6,12),2,true,true⟩,⟨0,7,(7,9),5,true,false⟩,⟨0,9,(7,11),3,true,true⟩,⟨0,9,(8,10),4,true,true⟩,⟨7,9,(8,13),1,false,false⟩,⟨0,7,(9,11),3,true,false⟩,⟨0,7,(10,12),2,true,false⟩,⟨0,7,(11,13),1,true,false⟩],[
  ([(0,8),(6,8),(6,11)],[.inl ((0,8),(6,8),C8RimCover.word 0 1 2 3 4 5 6 8),.inr ((0,8),(6,11),C8AdaptiveRow.word 0 8 9 10 11 6 7),.inr ((6,8),(6,11),C8AdaptiveRow.word 0 13 12 11 6 8 9)]),
  ([(1,4),(7,12),(2,11)],[.inl ((1,4),(7,12),C8RimCover.word 4 5 6 7 12 13 0 1),.inl ((1,4),(2,11),C8RimCover.word 2 3 4 1 0 13 12 11),.inl ((7,12),(2,11),C8RimCover.word 2 3 4 5 6 7 12 11)]),
  ([(2,5),(0,9),(5,10)],[.inl ((2,5),(0,9),C8RimCover.word 0 1 2 5 6 7 8 9),.inl ((2,5),(5,10),C8RimCover.word 10 11 12 13 0 1 2 5),.inl ((0,9),(5,10),C8RimCover.word 0 1 2 3 4 5 10 9)]),
  ([(3,6),(5,8),(4,13),(1,10)],[.inr ((3,6),(5,8),C8AdaptiveRow.word 7 6 3 4 5 8 9),.inl ((3,6),(4,13),C8RimCover.word 4 5 6 3 2 1 0 13),.inl ((3,6),(1,10),C8RimCover.word 1 2 3 6 7 8 9 10),.inl ((5,8),(4,13),C8RimCover.word 4 5 8 9 10 11 12 13),.inl ((5,8),(1,10),C8RimCover.word 1 2 3 4 5 8 9 10),.inl ((4,13),(1,10),C8RimCover.word 1 2 3 4 13 12 11 10)]),
  ([(4,7),(0,6)],[.inr ((4,7),(0,6),C8AdaptiveRow.word 0 6 5 4 7 8 9)]),
  ([(0,3),(4,9),(1,7)],[.inl ((0,3),(4,9),C8RimCover.word 3 4 9 10 11 12 13 0),.inr ((0,3),(1,7),C8AdaptiveRow.word 0 3 2 1 7 8 9),.inr ((4,9),(1,7),C8AdaptiveRow.word 0 1 7 6 5 4 9)]),
  ([(0,10),(9,12)],[.inr ((0,10),(9,12),C8AdaptiveRow.word 0 10 11 12 9 8 7)]),
  ([(0,11),(7,13)],[.inr ((0,11),(7,13),C8AdaptiveRow.word 0 11 12 13 7 8 9)]),
  ([(2,13),(8,12),(1,9)],[.inr ((2,13),(8,12),C8AdaptiveRow.word 0 1 2 13 12 8 9),.inr ((2,13),(1,9),C8AdaptiveRow.word 0 13 2 1 9 8 7),.inr ((8,12),(1,9),C8AdaptiveRow.word 7 8 12 13 0 1 9)]),
  ([(9,13),(2,8),(8,11),(3,12)],[.inr ((9,13),(2,8),C8AdaptiveRow.word 7 8 2 1 0 13 9),.inr ((9,13),(8,11),C8AdaptiveRow.word 0 13 9 10 11 8 7),.inr ((9,13),(3,12),C8AdaptiveRow.word 0 1 2 3 12 13 9),.inr ((2,8),(8,11),C8AdaptiveRow.word 0 1 2 8 11 10 9),.inr ((2,8),(3,12),C8AdaptiveRow.word 0 13 12 3 2 8 9),.inl ((8,11),(3,12),C8RimCover.word 3 4 5 6 7 8 11 12)]),
  ([(10,13),(2,7)],[.inl ((10,13),(2,7),C8RimCover.word 7 8 9 10 13 0 1 2)]),
  ([(1,12),(0,5)],[.inl ((1,12),(0,5),C8RimCover.word 1 2 3 4 5 0 13 12)]),
  ([(6,9),(1,6)],[.inl ((6,9),(1,6),C8RimCover.word 9 10 11 12 13 0 1 6)]),
  ([(7,10)],[]),
]⟩
private theorem check17 : C8AdaptiveRimCover.Checked p17 cover17 35 := by
  constructor <;> decide +kernel

private def p18 : List (Fin 14) := [0,7,10]
private def cover18 : C8AdaptiveRimCover.Plan 14 := ⟨[⟨0,7,(0,2),0,false,true⟩,⟨0,10,(0,5),0,false,true⟩,⟨7,10,(0,6),1,true,false⟩,⟨7,10,(0,8),1,false,false⟩,⟨0,7,(0,12),0,false,false⟩,⟨0,7,(1,3),1,false,true⟩,⟨0,10,(1,6),1,false,true⟩,⟨7,10,(1,7),0,false,false⟩,⟨0,7,(1,11),1,false,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨0,10,(2,7),2,false,true⟩,⟨7,10,(2,10),5,true,false⟩,⟨0,10,(2,13),2,false,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨0,10,(3,8),3,false,true⟩,⟨7,10,(3,9),4,true,true⟩,⟨7,10,(3,11),4,true,false⟩,⟨0,10,(3,12),3,false,false⟩,⟨0,7,(3,13),1,true,true⟩,⟨0,7,(4,6),4,false,true⟩,⟨7,10,(4,8),3,true,true⟩,⟨0,10,(4,9),4,false,true⟩,⟨7,10,(4,12),3,true,false⟩,⟨0,7,(5,7),5,false,false⟩,⟨0,10,(5,10),5,false,false⟩,⟨0,7,(5,11),3,true,true⟩,⟨7,10,(5,13),2,true,false⟩,⟨0,7,(6,10),4,true,true⟩,⟨0,7,(7,9),5,true,false⟩,⟨0,10,(7,12),2,true,true⟩,⟨0,7,(8,10),4,true,false⟩,⟨0,10,(8,11),3,true,true⟩,⟨0,7,(9,11),3,true,false⟩,⟨7,10,(9,13),2,false,false⟩,⟨0,7,(10,12),2,true,false⟩,⟨0,7,(11,13),1,true,false⟩],[
  ([(4,13),(1,10),(7,10)],[.inl ((4,13),(1,10),C8RimCover.word 1 2 3 4 13 12 11 10),.inl ((4,13),(7,10),C8RimCover.word 4 5 6 7 10 11 12 13),.inl ((1,10),(7,10),C8RimCover.word 1 2 3 4 5 6 7 10)]),
  ([(8,13),(2,11),(5,8)],[.inl ((8,13),(2,11),C8RimCover.word 8 9 10 11 2 1 0 13),.inl ((8,13),(5,8),C8RimCover.word 13 0 1 2 3 4 5 8),.inl ((2,11),(5,8),C8RimCover.word 2 3 4 5 8 9 10 11)]),
  ([(6,11),(0,9),(2,5)],[.inl ((6,11),(0,9),C8RimCover.word 6 7 8 9 0 13 12 11),.inl ((6,11),(2,5),C8RimCover.word 5 6 11 12 13 0 1 2),.inl ((0,9),(2,5),C8RimCover.word 0 1 2 5 6 7 8 9)]),
  ([(7,11),(0,10),(0,4),(3,7)],[.inl ((7,11),(0,10),C8RimCover.word 7 8 9 10 0 13 12 11),.inl ((7,11),(0,4),C8RimCover.word 4 5 6 7 11 12 13 0),.inl ((7,11),(3,7),C8RimCover.word 11 12 13 0 1 2 3 7),.inl ((0,10),(0,4),C8RimCover.word 4 5 6 7 8 9 10 0),.inl ((0,10),(3,7),C8RimCover.word 0 1 2 3 7 8 9 10),.inl ((0,4),(3,7),C8RimCover.word 0 1 2 3 7 6 5 4)]),
  ([(4,10),(8,12),(2,6)],[.inl ((4,10),(8,12),C8RimCover.word 4 5 6 7 8 12 11 10),.inl ((4,10),(2,6),C8RimCover.word 2 3 4 10 9 8 7 6),.inl ((8,12),(2,6),C8RimCover.word 6 7 8 12 13 0 1 2)]),
  ([(7,13),(2,12),(5,9)],[.inl ((7,13),(2,12),C8RimCover.word 2 3 4 5 6 7 13 12),.inl ((7,13),(5,9),C8RimCover.word 5 6 7 13 12 11 10 9),.inl ((2,12),(5,9),C8RimCover.word 2 3 4 5 9 10 11 12)]),
  ([(6,12),(2,8),(1,13)],[.inl ((6,12),(2,8),C8RimCover.word 6 7 8 2 1 0 13 12),.inl ((6,12),(1,13),C8RimCover.word 1 2 3 4 5 6 12 13),.inl ((2,8),(1,13),C8RimCover.word 1 2 8 9 10 11 12 13)]),
  ([(1,9),(6,8)],[.inl ((1,9),(6,8),C8RimCover.word 1 2 3 4 5 6 8 9)]),
  ([(6,9)],[]),
  ([(4,7)],[]),
  ([(9,12)],[]),
  ([(1,12)],[]),
  ([(10,13)],[]),
  ([(0,11)],[]),
  ([(1,5)],[]),
  ([(0,3)],[]),
  ([(1,4)],[]),
  ([(3,6)],[]),
]⟩
private theorem check18 : C8AdaptiveRimCover.Checked p18 cover18 35 := by
  constructor <;> decide +kernel

private def p19 : List (Fin 14) := [0,7,11]
private def cover19 : C8AdaptiveRimCover.Plan 14 := ⟨[⟨0,7,(0,2),0,false,true⟩,⟨7,11,(0,5),2,true,false⟩,⟨0,11,(0,6),0,false,true⟩,⟨7,11,(0,9),2,false,false⟩,⟨0,7,(0,12),0,false,false⟩,⟨0,7,(1,3),1,false,true⟩,⟨7,11,(1,6),1,true,false⟩,⟨0,11,(1,7),1,false,true⟩,⟨0,7,(1,11),1,false,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨7,11,(2,7),0,false,false⟩,⟨0,11,(2,8),2,false,true⟩,⟨0,7,(2,10),2,false,false⟩,⟨7,11,(2,11),5,true,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨0,11,(3,9),3,false,true⟩,⟨7,11,(3,12),4,true,false⟩,⟨0,11,(3,13),3,false,false⟩,⟨0,7,(4,6),4,false,true⟩,⟨0,7,(4,8),4,false,false⟩,⟨7,11,(4,9),3,true,true⟩,⟨0,11,(4,10),4,false,true⟩,⟨0,11,(4,12),4,false,false⟩,⟨7,11,(4,13),3,true,false⟩,⟨0,7,(5,7),5,false,false⟩,⟨7,11,(5,8),2,true,true⟩,⟨0,11,(5,11),5,false,false⟩,⟨0,7,(6,10),4,true,true⟩,⟨0,7,(7,9),5,true,false⟩,⟨0,11,(7,13),1,true,true⟩,⟨0,7,(8,10),4,true,false⟩,⟨0,11,(8,12),2,true,true⟩,⟨0,7,(9,11),3,true,false⟩,⟨0,7,(10,12),2,true,false⟩,⟨7,11,(10,13),3,false,false⟩,⟨0,7,(11,13),1,true,false⟩],[
  ([(3,8),(6,11),(1,12)],[.inl ((3,8),(6,11),C8RimCover.word 3 4 5 6 11 10 9 8),.inl ((3,8),(1,12),C8RimCover.word 1 2 3 8 9 10 11 12),.inl ((6,11),(1,12),C8RimCover.word 1 2 3 4 5 6 11 12)]),
  ([(1,10),(7,12),(1,4)],[.inl ((1,10),(7,12),C8RimCover.word 7 8 9 10 1 0 13 12),.inl ((1,10),(1,4),C8RimCover.word 4 5 6 7 8 9 10 1),.inl ((7,12),(1,4),C8RimCover.word 4 5 6 7 12 13 0 1)]),
  ([(0,10),(7,11),(3,7),(0,4)],[.inl ((0,10),(7,11),C8RimCover.word 7 8 9 10 0 13 12 11),.inl ((0,10),(3,7),C8RimCover.word 0 1 2 3 7 8 9 10),.inl ((0,10),(0,4),C8RimCover.word 4 5 6 7 8 9 10 0),.inl ((7,11),(3,7),C8RimCover.word 11 12 13 0 1 2 3 7),.inl ((7,11),(0,4),C8RimCover.word 4 5 6 7 11 12 13 0),.inl ((3,7),(0,4),C8RimCover.word 0 1 2 3 7 6 5 4)]),
  ([(8,13),(5,10),(2,13)],[.inl ((8,13),(5,10),C8RimCover.word 5 6 7 8 13 12 11 10),.inl ((8,13),(2,13),C8RimCover.word 2 3 4 5 6 7 8 13),.inl ((5,10),(2,13),C8RimCover.word 2 3 4 5 10 11 12 13)]),
  ([(0,8),(2,12),(5,9)],[.inl ((0,8),(2,12),C8RimCover.word 0 1 2 12 11 10 9 8),.inl ((0,8),(5,9),C8RimCover.word 0 1 2 3 4 5 9 8),.inl ((2,12),(5,9),C8RimCover.word 2 3 4 5 9 10 11 12)]),
  ([(3,11),(9,13),(1,5)],[.inl ((3,11),(9,13),C8RimCover.word 9 10 11 3 2 1 0 13),.inl ((3,11),(1,5),C8RimCover.word 3 4 5 1 0 13 12 11),.inl ((9,13),(1,5),C8RimCover.word 5 6 7 8 9 13 0 1)]),
  ([(1,9),(6,8),(5,13)],[.inl ((1,9),(6,8),C8RimCover.word 1 2 3 4 5 6 8 9),.inl ((1,9),(5,13),C8RimCover.word 5 6 7 8 9 1 0 13),.inl ((6,8),(5,13),C8RimCover.word 5 6 8 9 10 11 12 13)]),
  ([(6,12),(1,13)],[.inl ((6,12),(1,13),C8RimCover.word 1 2 3 4 5 6 12 13)]),
  ([(3,6)],[]),
  ([(2,5)],[]),
  ([(2,6)],[]),
  ([(9,12)],[]),
  ([(4,7)],[]),
  ([(8,11)],[]),
  ([(0,11)],[]),
  ([(7,10)],[]),
  ([(0,3)],[]),
  ([(6,9)],[]),
]⟩
private theorem check19 : C8AdaptiveRimCover.Checked p19 cover19 35 := by
  constructor <;> decide +kernel

private def p20 : List (Fin 14) := [0,7,12]
private def cover20 : C8AdaptiveRimCover.Plan 14 := ⟨[⟨0,7,(0,2),0,false,true⟩,⟨7,12,(0,4),3,true,false⟩,⟨7,12,(0,10),3,false,false⟩,⟨0,7,(0,12),0,false,false⟩,⟨0,7,(1,3),1,false,true⟩,⟨7,12,(1,5),2,true,false⟩,⟨7,12,(1,9),2,false,false⟩,⟨0,7,(1,11),1,false,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨7,12,(2,6),1,true,false⟩,⟨7,12,(2,8),1,false,false⟩,⟨0,7,(2,10),2,false,false⟩,⟨7,12,(2,12),5,true,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨7,12,(3,7),0,false,false⟩,⟨0,7,(3,9),3,false,false⟩,⟨7,12,(3,11),4,true,true⟩,⟨7,12,(3,13),4,true,false⟩,⟨0,7,(4,6),4,false,true⟩,⟨0,7,(4,8),4,false,false⟩,⟨7,12,(4,10),3,true,true⟩,⟨0,7,(4,12),2,true,true⟩,⟨0,12,(4,13),4,false,false⟩,⟨0,7,(5,7),5,false,false⟩,⟨7,12,(5,9),2,true,true⟩,⟨0,7,(5,11),3,true,true⟩,⟨7,12,(6,8),1,true,true⟩,⟨0,7,(6,10),4,true,true⟩,⟨0,7,(7,9),5,true,false⟩,⟨0,7,(8,10),4,true,false⟩,⟨0,12,(8,13),1,true,true⟩,⟨0,7,(9,11),3,true,false⟩,⟨0,7,(10,12),2,true,false⟩,⟨7,12,(11,13),4,false,false⟩],[
  ([(1,10),(1,13),(6,11),(4,7),(0,6)],[.inr ((1,10),(1,13),C8AdaptiveRow.word 0 13 1 10 9 8 7),.inl ((1,10),(6,11),C8RimCover.word 1 2 3 4 5 6 11 10),.inl ((1,10),(4,7),C8RimCover.word 1 2 3 4 7 8 9 10),.inr ((1,10),(0,6),C8AdaptiveRow.word 7 6 0 1 10 11 12),.inr ((1,13),(6,11),C8AdaptiveRow.word 0 1 13 12 11 6 7),.inr ((1,13),(4,7),C8AdaptiveRow.word 0 13 1 2 3 4 7),.inl ((1,13),(0,6),C8RimCover.word 1 2 3 4 5 6 0 13),.inl ((6,11),(4,7),C8RimCover.word 4 5 6 11 10 9 8 7),.inr ((6,11),(0,6),C8AdaptiveRow.word 0 6 11 10 9 8 7),.inr ((4,7),(0,6),C8AdaptiveRow.word 7 4 5 6 0 13 12)]),
  ([(2,11),(10,13),(0,5),(8,11)],[.inr ((2,11),(10,13),C8AdaptiveRow.word 0 1 2 11 10 13 12),.inl ((2,11),(0,5),C8RimCover.word 2 3 4 5 0 13 12 11),.inl ((2,11),(8,11),C8RimCover.word 2 3 4 5 6 7 8 11),.inl ((10,13),(0,5),C8RimCover.word 5 6 7 8 9 10 13 0),.inr ((10,13),(8,11),C8AdaptiveRow.word 0 13 10 9 8 11 12),.inl ((0,5),(8,11),C8RimCover.word 5 6 7 8 11 12 13 0)]),
  ([(5,10),(2,13),(0,9),(1,4)],[.inl ((5,10),(2,13),C8RimCover.word 2 3 4 5 10 11 12 13),.inl ((5,10),(0,9),C8RimCover.word 0 1 2 3 4 5 10 9),.inl ((5,10),(1,4),C8RimCover.word 4 5 10 11 12 13 0 1),.inl ((2,13),(0,9),C8RimCover.word 0 1 2 13 12 11 10 9),.inr ((2,13),(1,4),C8AdaptiveRow.word 0 1 4 3 2 13 12),.inl ((0,9),(1,4),C8RimCover.word 0 1 4 5 6 7 8 9)]),
  ([(3,12),(6,9),(6,12),(2,7)],[.inl ((3,12),(6,9),C8RimCover.word 3 4 5 6 9 10 11 12),.inr ((3,12),(6,12),C8AdaptiveRow.word 0 1 2 3 12 6 7),.inl ((3,12),(2,7),C8RimCover.word 2 3 12 11 10 9 8 7),.inr ((6,9),(6,12),C8AdaptiveRow.word 0 13 12 6 9 8 7),.inl ((6,9),(2,7),C8RimCover.word 2 3 4 5 6 9 8 7),.inr ((6,12),(2,7),C8AdaptiveRow.word 7 2 3 4 5 6 12)]),
  ([(4,9),(7,12),(9,13),(1,12)],[.inl ((4,9),(7,12),C8RimCover.word 4 5 6 7 12 11 10 9),.inr ((4,9),(9,13),C8AdaptiveRow.word 0 13 9 4 5 6 7),.inl ((4,9),(1,12),C8RimCover.word 1 2 3 4 9 10 11 12),.inr ((7,12),(9,13),C8AdaptiveRow.word 0 13 9 10 11 12 7),.inl ((7,12),(1,12),C8RimCover.word 1 2 3 4 5 6 7 12),.inr ((9,13),(1,12),C8AdaptiveRow.word 0 1 12 13 9 8 7)]),
  ([(5,13),(3,8),(8,12)],[.inr ((5,13),(3,8),C8AdaptiveRow.word 0 13 5 4 3 8 7),.inr ((5,13),(8,12),C8AdaptiveRow.word 0 13 5 6 7 8 12),.inr ((3,8),(8,12),C8AdaptiveRow.word 7 6 5 4 3 8 12)]),
  ([(1,6),(7,10)],[.inl ((1,6),(7,10),C8RimCover.word 6 7 10 11 12 13 0 1)]),
  ([(9,12),(7,11)],[.inr ((9,12),(7,11),C8AdaptiveRow.word 0 13 12 9 10 11 7)]),
  ([(0,3),(1,7)],[.inr ((0,3),(1,7),C8AdaptiveRow.word 7 1 2 3 0 13 12)]),
  ([(0,8),(5,8)],[.inr ((0,8),(5,8),C8AdaptiveRow.word 7 6 5 8 0 13 12)]),
  ([(0,11)],[]),
  ([(3,6)],[]),
  ([(7,13)],[]),
  ([(2,5)],[]),
]⟩
private theorem check20 : C8AdaptiveRimCover.Checked p20 cover20 35 := by
  constructor <;> decide +kernel

private def p21 : List (Fin 14) := [0,9,11]
private def cover21 : C8AdaptiveRimCover.Plan 14 := ⟨[⟨0,9,(0,4),0,false,true⟩,⟨0,11,(0,6),0,false,true⟩,⟨0,9,(1,5),1,false,true⟩,⟨0,11,(1,7),1,false,true⟩,⟨9,11,(1,10),1,false,false⟩,⟨0,9,(1,13),1,false,false⟩,⟨0,9,(2,6),2,false,true⟩,⟨0,11,(2,8),2,false,true⟩,⟨0,9,(2,12),2,false,false⟩,⟨0,9,(3,7),3,false,true⟩,⟨0,11,(3,9),3,false,true⟩,⟨0,9,(3,11),3,false,false⟩,⟨0,11,(3,13),3,false,false⟩,⟨0,9,(4,8),4,false,true⟩,⟨0,11,(4,10),4,false,true⟩,⟨0,11,(4,12),4,false,false⟩,⟨0,9,(5,9),5,false,false⟩,⟨9,11,(5,10),4,true,true⟩,⟨0,11,(5,11),5,false,false⟩,⟨0,9,(5,13),1,true,true⟩,⟨0,9,(6,12),2,true,true⟩,⟨0,9,(7,11),3,true,true⟩,⟨0,11,(7,13),1,true,true⟩,⟨0,9,(8,10),4,true,true⟩,⟨0,11,(8,12),2,true,true⟩],[
  ([(0,10),(6,10),(6,11)],[.inl ((0,10),(6,10),C8RimCover.word 0 1 2 3 4 5 6 10),.inr ((0,10),(6,11),C8AdaptiveRow.word 0 10 9 8 7 6 11),.inr ((6,10),(6,11),C8AdaptiveRow.word 0 13 12 11 6 10 9)]),
  ([(0,12),(7,10),(2,10)],[.inr ((0,12),(7,10),C8AdaptiveRow.word 0 12 11 10 7 8 9),.inr ((0,12),(2,10),C8AdaptiveRow.word 9 10 2 1 0 12 11),.inr ((7,10),(2,10),C8AdaptiveRow.word 0 1 2 10 7 8 9)]),
  ([(11,13),(7,12),(1,12)],[.inr ((11,13),(7,12),C8AdaptiveRow.word 0 13 11 12 7 8 9),.inr ((11,13),(1,12),C8AdaptiveRow.word 0 1 12 13 11 10 9),.inl ((7,12),(1,12),C8RimCover.word 1 2 3 4 5 6 7 12)]),
  ([(9,13),(2,11)],[.inr ((9,13),(2,11),C8AdaptiveRow.word 0 1 2 11 12 13 9)]),
  ([(3,5),(4,9),(0,8)],[.inr ((3,5),(4,9),C8AdaptiveRow.word 0 1 2 3 5 4 9),.inl ((3,5),(0,8),C8RimCover.word 0 1 2 3 5 6 7 8),.inr ((4,9),(0,8),C8AdaptiveRow.word 0 8 7 6 5 4 9)]),
  ([(0,11),(4,13),(2,7)],[.inl ((0,11),(4,13),C8RimCover.word 0 1 2 3 4 13 12 11),.inl ((0,11),(2,7),C8RimCover.word 0 1 2 7 8 9 10 11),.inl ((4,13),(2,7),C8RimCover.word 4 5 6 7 2 1 0 13)]),
  ([(9,12),(0,5),(3,8)],[.inl ((9,12),(0,5),C8RimCover.word 5 6 7 8 9 12 13 0),.inl ((9,12),(3,8),C8RimCover.word 8 9 12 13 0 1 2 3),.inl ((0,5),(3,8),C8RimCover.word 0 1 2 3 8 7 6 5)]),
  ([(9,11),(1,6),(2,13)],[.inr ((9,11),(1,6),C8AdaptiveRow.word 0 1 6 7 8 9 11),.inr ((9,11),(2,13),C8AdaptiveRow.word 0 1 2 13 12 11 9),.inl ((1,6),(2,13),C8RimCover.word 2 3 4 5 6 1 0 13)]),
  ([(10,13),(3,12),(1,11)],[.inl ((10,13),(3,12),C8RimCover.word 10 11 12 3 2 1 0 13),.inr ((10,13),(1,11),C8AdaptiveRow.word 0 1 11 12 13 10 9),.inr ((3,12),(1,11),C8AdaptiveRow.word 0 13 12 3 2 1 11)]),
  ([(8,11),(10,12)],[.inr ((8,11),(10,12),C8AdaptiveRow.word 0 13 12 10 9 8 11)]),
  ([(5,7),(1,9),(0,3)],[.inl ((5,7),(1,9),C8RimCover.word 1 2 3 4 5 7 8 9),.inr ((5,7),(0,3),C8AdaptiveRow.word 0 3 4 5 7 8 9),.inr ((1,9),(0,3),C8AdaptiveRow.word 0 3 2 1 9 10 11)]),
  ([(4,6),(1,4)],[.inr ((4,6),(1,4),C8AdaptiveRow.word 0 1 4 6 7 8 9)]),
  ([(6,8),(3,6)],[.inr ((6,8),(3,6),C8AdaptiveRow.word 0 1 2 3 6 8 9)]),
  ([(2,4),(5,8)],[.inr ((2,4),(5,8),C8AdaptiveRow.word 0 1 2 4 5 8 9)]),
  ([(1,3),(4,7)],[.inr ((1,3),(4,7),C8AdaptiveRow.word 0 1 3 4 7 8 9)]),
  ([(0,2),(2,5)],[.inr ((0,2),(2,5),C8AdaptiveRow.word 0 2 5 6 7 8 9)]),
  ([(7,9),(8,13)],[.inr ((7,9),(8,13),C8AdaptiveRow.word 0 13 8 7 9 10 11)]),
  ([(0,9),(6,9)],[.inl ((0,9),(6,9),C8RimCover.word 0 1 2 3 4 5 6 9)]),
]⟩
private theorem check21 : C8AdaptiveRimCover.Checked p21 cover21 35 := by
  constructor <;> decide +kernel

private def p22 : List (Fin 14) := [0,9,12]
private def cover22 : C8AdaptiveRimCover.Plan 14 := ⟨[⟨0,9,(0,4),0,false,true⟩,⟨9,12,(0,6),3,true,false⟩,⟨0,9,(1,5),1,false,true⟩,⟨9,12,(1,7),2,true,false⟩,⟨9,12,(1,11),2,false,false⟩,⟨0,9,(1,13),1,false,false⟩,⟨0,9,(2,6),2,false,true⟩,⟨9,12,(2,8),1,true,false⟩,⟨9,12,(2,10),1,false,false⟩,⟨0,9,(2,12),2,false,false⟩,⟨0,9,(3,7),3,false,true⟩,⟨9,12,(3,9),0,false,false⟩,⟨0,9,(3,11),3,false,false⟩,⟨0,9,(4,8),4,false,true⟩,⟨0,9,(4,10),4,false,false⟩,⟨9,12,(4,12),5,true,false⟩,⟨0,12,(4,13),4,false,false⟩,⟨0,9,(5,9),5,false,false⟩,⟨9,12,(5,11),4,true,true⟩,⟨9,12,(5,13),4,true,false⟩,⟨9,12,(6,10),3,true,true⟩,⟨0,9,(6,12),2,true,true⟩,⟨0,9,(7,11),3,true,true⟩,⟨0,9,(8,10),4,true,true⟩,⟨0,12,(8,13),1,true,true⟩],[
  ([(9,13),(3,13),(2,11)],[.inl ((9,13),(3,13),C8RimCover.word 3 4 5 6 7 8 9 13),.inr ((9,13),(2,11),C8AdaptiveRow.word 0 1 2 11 12 13 9),.inr ((3,13),(2,11),C8AdaptiveRow.word 0 13 3 2 11 10 9)]),
  ([(9,11),(2,13),(7,13)],[.inr ((9,11),(2,13),C8AdaptiveRow.word 0 1 2 13 12 11 9),.inr ((9,11),(7,13),C8AdaptiveRow.word 0 13 7 8 9 11 12),.inr ((2,13),(7,13),C8AdaptiveRow.word 0 1 2 13 7 8 9)]),
  ([(10,12),(3,12),(8,11)],[.inr ((10,12),(3,12),C8AdaptiveRow.word 0 1 2 3 12 10 9),.inr ((10,12),(8,11),C8AdaptiveRow.word 0 13 12 10 11 8 9),.inl ((3,12),(8,11),C8RimCover.word 3 4 5 6 7 8 11 12)]),
  ([(0,10),(7,12)],[.inr ((0,10),(7,12),C8AdaptiveRow.word 0 10 11 12 7 8 9)]),
  ([(9,12),(4,9),(1,6)],[.inl ((9,12),(4,9),C8RimCover.word 12 13 0 1 2 3 4 9),.inl ((9,12),(1,6),C8RimCover.word 6 7 8 9 12 13 0 1),.inl ((4,9),(1,6),C8RimCover.word 1 2 3 4 9 8 7 6)]),
  ([(0,12),(3,8),(0,5),(7,10)],[.inr ((0,12),(3,8),C8AdaptiveRow.word 9 8 3 2 1 0 12),.inr ((0,12),(0,5),C8AdaptiveRow.word 9 8 7 6 5 0 12),.inr ((0,12),(7,10),C8AdaptiveRow.word 0 12 11 10 7 8 9),.inl ((3,8),(0,5),C8RimCover.word 0 1 2 3 8 7 6 5),.inl ((3,8),(7,10),C8RimCover.word 3 4 5 6 7 10 9 8),.inl ((0,5),(7,10),C8RimCover.word 5 6 7 10 11 12 13 0)]),
  ([(0,11),(2,7),(6,11)],[.inl ((0,11),(2,7),C8RimCover.word 0 1 2 7 8 9 10 11),.inl ((0,11),(6,11),C8RimCover.word 0 1 2 3 4 5 6 11),.inl ((2,7),(6,11),C8RimCover.word 6 7 2 1 0 13 12 11)]),
  ([(1,12),(0,2),(5,10)],[.inr ((1,12),(0,2),C8AdaptiveRow.word 0 2 1 12 11 10 9),.inl ((1,12),(5,10),C8RimCover.word 1 2 3 4 5 10 11 12),.inr ((0,2),(5,10),C8AdaptiveRow.word 0 2 3 4 5 10 9)]),
  ([(10,13),(1,9)],[.inr ((10,13),(1,9),C8AdaptiveRow.word 9 1 0 13 10 11 12)]),
  ([(8,12),(1,10),(11,13)],[.inr ((8,12),(1,10),C8AdaptiveRow.word 0 1 10 11 12 8 9),.inr ((8,12),(11,13),C8AdaptiveRow.word 0 13 11 10 9 8 12),.inr ((1,10),(11,13),C8AdaptiveRow.word 9 10 1 0 13 11 12)]),
  ([(2,5),(6,8)],[.inr ((2,5),(6,8),C8AdaptiveRow.word 0 1 2 5 6 8 9)]),
  ([(5,7),(1,4)],[.inr ((5,7),(1,4),C8AdaptiveRow.word 0 1 4 5 7 8 9)]),
  ([(3,6),(7,9)],[.inr ((3,6),(7,9),C8AdaptiveRow.word 0 1 2 3 6 7 9)]),
  ([(4,6),(6,9),(0,8)],[.inr ((4,6),(6,9),C8AdaptiveRow.word 0 1 2 3 4 6 9),.inl ((4,6),(0,8),C8RimCover.word 0 1 2 3 4 6 7 8),.inr ((6,9),(0,8),C8AdaptiveRow.word 9 6 7 8 0 13 12)]),
  ([(1,3),(4,7)],[.inr ((1,3),(4,7),C8AdaptiveRow.word 0 1 3 4 7 8 9)]),
  ([(2,4),(5,8)],[.inr ((2,4),(5,8),C8AdaptiveRow.word 0 1 2 4 5 8 9)]),
  ([(0,9),(0,3)],[.inl ((0,9),(0,3),C8RimCover.word 3 4 5 6 7 8 9 0)]),
  ([(3,5)],[]),
]⟩
private theorem check22 : C8AdaptiveRimCover.Checked p22 cover22 35 := by
  constructor <;> decide +kernel

private def p23 : List (Fin 14) := [0,10,12]
private def cover23 : C8AdaptiveRimCover.Plan 14 := ⟨[⟨0,10,(0,5),0,false,true⟩,⟨0,10,(1,6),1,false,true⟩,⟨0,10,(2,7),2,false,true⟩,⟨10,12,(2,11),1,false,false⟩,⟨0,10,(2,13),2,false,false⟩,⟨0,10,(3,8),3,false,true⟩,⟨0,10,(3,12),3,false,false⟩,⟨0,10,(4,9),4,false,true⟩,⟨0,12,(4,13),4,false,false⟩,⟨0,10,(5,10),5,false,false⟩,⟨10,12,(6,11),4,true,true⟩,⟨0,10,(7,12),2,true,true⟩,⟨0,10,(8,11),3,true,true⟩,⟨0,12,(8,13),1,true,true⟩],[
  ([(0,11)],[]),
  ([(10,13)],[]),
  ([(9,12),(7,10)],[.inr ((9,12),(7,10),C8AdaptiveRow.word 0 13 12 9 8 7 10)]),
  ([(1,12),(0,3)],[.inr ((1,12),(0,3),C8AdaptiveRow.word 0 3 2 1 12 11 10)]),
  ([(4,7),(1,4),(1,10)],[.inr ((4,7),(1,4),C8AdaptiveRow.word 0 1 4 7 8 9 10),.inl ((4,7),(1,10),C8RimCover.word 1 2 3 4 7 8 9 10),.inl ((1,4),(1,10),C8RimCover.word 4 5 6 7 8 9 10 1)]),
  ([(3,6),(0,9),(6,9)],[.inl ((3,6),(0,9),C8RimCover.word 0 1 2 3 6 7 8 9),.inr ((3,6),(6,9),C8AdaptiveRow.word 0 1 2 3 6 9 10),.inl ((0,9),(6,9),C8RimCover.word 0 1 2 3 4 5 6 9)]),
  ([(5,8),(2,5)],[.inr ((5,8),(2,5),C8AdaptiveRow.word 0 1 2 5 8 9 10)]),
  ([(10,12),(4,12),(3,11),(5,13),(3,9),(0,6)],[.inl ((10,12),(4,12),C8RimCover.word 4 5 6 7 8 9 10 12),.inl ((10,12),(3,11),C8RimCover.word 10 11 3 2 1 0 13 12),.inl ((10,12),(5,13),C8RimCover.word 5 6 7 8 9 10 12 13),.inl ((10,12),(3,9),C8RimCover.word 9 10 12 13 0 1 2 3),.inl ((10,12),(0,6),C8RimCover.word 6 7 8 9 10 12 13 0),.inr ((4,12),(3,11),C8AdaptiveRow.word 0 13 12 4 3 11 10),.inr ((4,12),(5,13),C8AdaptiveRow.word 0 13 5 4 12 11 10),.inr ((4,12),(3,9),C8AdaptiveRow.word 0 13 12 4 3 9 10),.inr ((4,12),(0,6),C8AdaptiveRow.word 0 6 5 4 12 11 10),.inr ((3,11),(5,13),C8AdaptiveRow.word 0 13 5 4 3 11 10),.inr ((3,11),(3,9),C8AdaptiveRow.word 0 13 12 11 3 9 10),.inl ((3,11),(0,6),C8RimCover.word 3 4 5 6 0 13 12 11),.inl ((5,13),(3,9),C8RimCover.word 3 4 5 13 12 11 10 9),.inr ((5,13),(0,6),C8AdaptiveRow.word 0 6 5 13 12 11 10),.inl ((3,9),(0,6),C8RimCover.word 0 1 2 3 9 8 7 6)]),
  ([(0,12),(6,12),(4,10),(1,7),(5,11),(7,13)],[.inl ((0,12),(6,12),C8RimCover.word 0 1 2 3 4 5 6 12),.inl ((0,12),(4,10),C8RimCover.word 0 1 2 3 4 10 11 12),.inl ((0,12),(1,7),C8RimCover.word 0 1 7 8 9 10 11 12),.inl ((0,12),(5,11),C8RimCover.word 0 1 2 3 4 5 11 12),.inl ((0,12),(7,13),C8RimCover.word 7 8 9 10 11 12 0 13),.inr ((6,12),(4,10),C8AdaptiveRow.word 0 13 12 6 5 4 10),.inr ((6,12),(1,7),C8AdaptiveRow.word 0 1 7 6 12 11 10),.inr ((6,12),(5,11),C8AdaptiveRow.word 0 13 12 6 5 11 10),.inr ((6,12),(7,13),C8AdaptiveRow.word 0 13 7 6 12 11 10),.inl ((4,10),(1,7),C8RimCover.word 1 2 3 4 10 9 8 7),.inr ((4,10),(5,11),C8AdaptiveRow.word 0 13 12 11 5 4 10),.inl ((4,10),(7,13),C8RimCover.word 4 5 6 7 13 12 11 10),.inl ((1,7),(5,11),C8RimCover.word 5 6 7 1 0 13 12 11),.inr ((1,7),(7,13),C8AdaptiveRow.word 0 1 7 13 12 11 10),.inr ((5,11),(7,13),C8AdaptiveRow.word 0 13 7 6 5 11 10)]),
  ([(3,5),(6,10),(1,9)],[.inr ((3,5),(6,10),C8AdaptiveRow.word 0 1 2 3 5 6 10),.inl ((3,5),(1,9),C8RimCover.word 1 2 3 5 6 7 8 9),.inl ((6,10),(1,9),C8RimCover.word 1 2 3 4 5 6 10 9)]),
  ([(4,6),(2,10),(0,4)],[.inl ((4,6),(2,10),C8RimCover.word 2 3 4 6 7 8 9 10),.inr ((4,6),(0,4),C8AdaptiveRow.word 0 4 6 7 8 9 10),.inl ((2,10),(0,4),C8RimCover.word 2 3 4 0 13 12 11 10)]),
  ([(5,7),(0,8)],[.inl ((5,7),(0,8),C8RimCover.word 0 1 2 3 4 5 7 8)]),
  ([(2,4),(3,13),(4,8)],[.inr ((2,4),(3,13),C8AdaptiveRow.word 0 1 2 4 3 13 12),.inr ((2,4),(4,8),C8AdaptiveRow.word 0 1 2 4 8 9 10),.inl ((3,13),(4,8),C8RimCover.word 3 4 8 9 10 11 12 13)]),
  ([(6,8),(7,11),(2,6)],[.inr ((6,8),(7,11),C8AdaptiveRow.word 10 9 8 6 7 11 12),.inr ((6,8),(2,6),C8AdaptiveRow.word 0 1 2 6 8 9 10),.inl ((7,11),(2,6),C8RimCover.word 6 7 11 12 13 0 1 2)]),
  ([(11,13),(8,12),(2,8),(2,12)],[.inr ((11,13),(8,12),C8AdaptiveRow.word 0 13 11 10 9 8 12),.inl ((11,13),(2,8),C8RimCover.word 8 9 10 11 13 0 1 2),.inr ((11,13),(2,12),C8AdaptiveRow.word 0 1 2 12 13 11 10),.inr ((8,12),(2,8),C8AdaptiveRow.word 0 1 2 8 12 11 10),.inl ((8,12),(2,12),C8RimCover.word 2 3 4 5 6 7 8 12),.inr ((2,8),(2,12),C8AdaptiveRow.word 0 13 12 2 8 9 10)]),
  ([(7,9),(3,7)],[.inr ((7,9),(3,7),C8AdaptiveRow.word 0 1 2 3 7 9 10)]),
  ([(1,3),(5,9)],[.inr ((1,3),(5,9),C8AdaptiveRow.word 0 1 3 4 5 9 10)]),
  ([(0,10),(1,5)],[.inl ((0,10),(1,5),C8RimCover.word 0 1 5 6 7 8 9 10)]),
  ([(8,10),(9,13)],[.inr ((8,10),(9,13),C8AdaptiveRow.word 0 13 9 8 10 11 12)]),
  ([(1,13),(9,11)],[.inr ((1,13),(9,11),C8AdaptiveRow.word 0 1 13 12 11 9 10)]),
  ([(0,2),(1,11)],[.inr ((0,2),(1,11),C8AdaptiveRow.word 10 11 1 2 0 13 12)]),
]⟩
private theorem check23 : C8AdaptiveRimCover.Checked p23 cover23 35 := by
  constructor <;> decide +kernel

private def cells : List (Cell sharedRows14 35) := [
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
  .unique ⟨p15,cover15,check15⟩,
  .unique ⟨p16,cover16,check16⟩,
  .unique ⟨p17,cover17,check17⟩,
  .unique ⟨p18,cover18,check18⟩,
  .unique ⟨p19,cover19,check19⟩,
  .unique ⟨p20,cover20,check20⟩,
  .unique ⟨p21,cover21,check21⟩,
  .unique ⟨p22,cover22,check22⟩,
  .unique ⟨p23,cover23,check23⟩,
]
private theorem allProfiles : C8FastRimProfiles.normalized 14 3=cells.map profile := by decide +kernel

theorem bound14At3 {n : Nat} (G : Graph n) (f : Fin 14 → Fin n) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast 15) (avoid : ¬ContainsExact G 8) (x : Fin n)
    (away : ∀ i,x≠f i) (hits : 3≤G.neighbourCountOn f x) : (G.induced f).edgeCount≤35 :=
  actual G f (by decide) once rim longest avoid x away (by decide) hits
    sharedRows14 sharedCheck14 cells (allProfiles ▸ List.Subset.refl _)

#print axioms bound14At3
end Erdos556External.C8MixedRimCover
