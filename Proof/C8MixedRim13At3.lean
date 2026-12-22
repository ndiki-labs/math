module
import all C8MixedRimCover
import all C8SharedRim13

/-! Christian Hissibini, private. Checked attachment certificate schedule. -/
namespace Erdos556External.C8MixedRimCover
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def p0 : List (Fin 13) := [0,2,4]
private def cover0 : C8AdaptiveRimCover.Plan 13 := ⟨[⟨0,4,(0,9),0,false,false⟩,⟨0,2,(1,6),1,false,false⟩,⟨0,2,(1,9),4,true,true⟩,⟨0,4,(1,11),2,true,true⟩,⟨0,4,(2,7),2,false,false⟩,⟨0,4,(2,10),3,true,true⟩,⟨0,4,(3,6),3,false,false⟩,⟨2,4,(3,8),1,false,false⟩,⟨2,4,(3,11),4,true,true⟩,⟨0,4,(4,8),5,true,false⟩,⟨0,4,(5,9),4,true,false⟩,⟨0,4,(6,10),3,true,false⟩,⟨0,4,(7,11),2,true,false⟩,⟨0,4,(8,12),1,true,false⟩],[
  ([(0,3),(3,7)],[.inl ((0,3),(3,7),C8RimCover.word 7 8 9 10 11 12 0 3)]),
  ([(1,4),(1,10)],[.inl ((1,4),(1,10),C8RimCover.word 4 5 6 7 8 9 10 1)]),
  ([(2,5),(2,11),(4,9)],[.inl ((2,5),(2,11),C8RimCover.word 5 6 7 8 9 10 11 2),.inl ((2,5),(4,9),C8RimCover.word 2 3 4 9 8 7 6 5),.inr ((2,11),(4,9),C8AdaptiveRow.word 0 1 2 11 10 9 4)]),
  ([(2,12),(2,6),(0,10)],[.inl ((2,12),(2,6),C8RimCover.word 6 7 8 9 10 11 12 2),.inr ((2,12),(0,10),C8AdaptiveRow.word 0 10 11 12 2 3 4),.inl ((2,6),(0,10),C8RimCover.word 0 1 2 6 7 8 9 10)]),
  ([(0,2),(0,8),(5,10)],[.inl ((0,2),(0,8),C8RimCover.word 2 3 4 5 6 7 8 0),.inl ((0,2),(5,10),C8RimCover.word 2 3 4 5 10 11 12 0),.inl ((0,8),(5,10),C8RimCover.word 5 6 7 8 0 12 11 10)]),
  ([(1,3),(6,11)],[.inl ((1,3),(6,11),C8RimCover.word 3 4 5 6 11 12 0 1)]),
  ([(2,4),(7,12)],[.inl ((2,4),(7,12),C8RimCover.word 4 5 6 7 12 0 1 2)]),
  ([(1,12),(3,5)],[.inr ((1,12),(3,5),C8AdaptiveRow.word 0 12 1 2 3 5 4)]),
  ([(7,9),(4,7),(0,5)],[.inr ((7,9),(4,7),C8AdaptiveRow.word 0 12 11 10 9 7 4),.inl ((7,9),(0,5),C8RimCover.word 5 6 7 9 10 11 12 0),.inl ((4,7),(0,5),C8RimCover.word 0 1 2 3 4 7 6 5)]),
  ([(8,10),(5,8)],[.inr ((8,10),(5,8),C8AdaptiveRow.word 0 12 11 10 8 5 4)]),
  ([(9,11),(4,12)],[.inl ((9,11),(4,12),C8RimCover.word 4 5 6 7 8 9 11 12)]),
  ([(6,8),(9,12)],[.inr ((6,8),(9,12),C8AdaptiveRow.word 0 12 9 8 6 5 4)]),
  ([(5,7),(8,11)],[.inr ((5,7),(8,11),C8AdaptiveRow.word 0 12 11 8 7 5 4)]),
  ([(10,12),(7,10)],[.inr ((10,12),(7,10),C8AdaptiveRow.word 0 12 10 7 6 5 4)]),
  ([(0,4),(6,9)],[.inl ((0,4),(6,9),C8RimCover.word 4 5 6 9 10 11 12 0)]),
  ([(0,11),(3,12)],[.inr ((0,11),(3,12),C8AdaptiveRow.word 2 1 0 11 12 3 4)]),
  ([(1,5),(4,6)],[.inr ((1,5),(4,6),C8AdaptiveRow.word 0 1 5 6 4 3 2)]),
]⟩
private theorem check0 : C8AdaptiveRimCover.Checked p0 cover0 31 := by
  constructor <;> decide +kernel

private def p1 : List (Fin 13) := [0,2,5]
private def cover1 : C8AdaptiveRimCover.Plan 13 := ⟨[⟨2,5,(0,8),2,true,false⟩,⟨0,5,(0,10),0,false,false⟩,⟨0,2,(1,6),1,false,false⟩,⟨2,5,(1,9),1,true,false⟩,⟨0,5,(1,12),1,true,true⟩,⟨2,5,(2,10),0,false,false⟩,⟨0,5,(2,11),2,true,true⟩,⟨0,5,(3,7),3,false,false⟩,⟨2,5,(3,12),3,true,true⟩,⟨0,5,(4,6),4,false,false⟩,⟨2,5,(4,8),2,false,false⟩,⟨0,5,(4,9),4,true,true⟩,⟨0,5,(5,8),5,true,false⟩,⟨2,5,(5,10),5,true,false⟩,⟨0,5,(6,9),4,true,false⟩,⟨2,5,(6,11),4,true,false⟩,⟨0,5,(7,10),3,true,false⟩,⟨2,5,(7,12),3,true,false⟩,⟨0,5,(8,11),2,true,false⟩,⟨0,5,(9,12),1,true,false⟩],[
  ([(0,5),(3,8),(9,11)],[.inl ((0,5),(3,8),C8RimCover.word 0 1 2 3 8 7 6 5),.inl ((0,5),(9,11),C8RimCover.word 5 6 7 8 9 11 12 0),.inl ((3,8),(9,11),C8RimCover.word 8 9 11 12 0 1 2 3)]),
  ([(2,7),(4,12),(8,10)],[.inl ((2,7),(4,12),C8RimCover.word 4 5 6 7 2 1 0 12),.inl ((2,7),(8,10),C8RimCover.word 7 8 10 11 12 0 1 2),.inl ((4,12),(8,10),C8RimCover.word 4 5 6 7 8 10 11 12)]),
  ([(7,11),(1,10),(2,5)],[.inl ((7,11),(1,10),C8RimCover.word 7 8 9 10 1 0 12 11),.inl ((7,11),(2,5),C8RimCover.word 5 6 7 11 12 0 1 2),.inl ((1,10),(2,5),C8RimCover.word 1 2 5 6 7 8 9 10)]),
  ([(8,12),(5,9),(1,4)],[.inl ((8,12),(5,9),C8RimCover.word 5 6 7 8 12 11 10 9),.inl ((8,12),(1,4),C8RimCover.word 4 5 6 7 8 12 0 1),.inl ((5,9),(1,4),C8RimCover.word 4 5 9 10 11 12 0 1)]),
  ([(3,11),(5,7)],[.inl ((3,11),(5,7),C8RimCover.word 3 4 5 7 8 9 10 11)]),
  ([(6,10),(0,9),(0,3)],[.inl ((6,10),(0,9),C8RimCover.word 6 7 8 9 0 12 11 10),.inl ((6,10),(0,3),C8RimCover.word 3 4 5 6 10 11 12 0),.inl ((0,9),(0,3),C8RimCover.word 3 4 5 6 7 8 9 0)]),
  ([(1,11),(1,5)],[.inl ((1,11),(1,5),C8RimCover.word 5 6 7 8 9 10 11 1)]),
  ([(2,12),(2,6)],[.inl ((2,12),(2,6),C8RimCover.word 6 7 8 9 10 11 12 2)]),
  ([(4,7),(0,4)],[.inl ((4,7),(0,4),C8RimCover.word 7 8 9 10 11 12 0 4)]),
  ([(6,8)],[]),
  ([(3,6)],[]),
  ([(10,12)],[]),
  ([(3,5)],[]),
  ([(1,3)],[]),
  ([(7,9)],[]),
  ([(0,2)],[]),
  ([(0,11)],[]),
  ([(2,4)],[]),
]⟩
private theorem check1 : C8AdaptiveRimCover.Checked p1 cover1 31 := by
  constructor <;> decide +kernel

private def p2 : List (Fin 13) := [0,2,10]
private def cover2 : C8AdaptiveRimCover.Plan 13 := ⟨[⟨2,10,(0,4),2,false,false⟩,⟨0,10,(0,5),0,false,true⟩,⟨2,10,(1,3),1,false,false⟩,⟨2,10,(1,6),1,true,true⟩,⟨0,2,(1,9),4,true,true⟩,⟨2,10,(2,5),0,false,true⟩,⟨0,10,(2,7),2,false,true⟩,⟨2,10,(3,6),1,false,true⟩,⟨0,10,(3,8),3,false,true⟩,⟨0,10,(3,12),3,false,false⟩,⟨2,10,(4,7),2,false,true⟩,⟨0,10,(4,9),4,false,true⟩,⟨2,10,(5,8),3,false,true⟩,⟨0,10,(5,10),5,false,false⟩,⟨2,10,(6,9),4,false,true⟩,⟨2,10,(6,11),4,false,false⟩,⟨2,10,(7,10),5,false,false⟩,⟨0,10,(7,11),2,true,true⟩,⟨2,10,(8,12),3,true,true⟩,⟨2,10,(9,11),4,true,true⟩],[
  ([(2,10),(7,12),(2,4)],[.inl ((2,10),(7,12),C8RimCover.word 7 8 9 10 2 1 0 12),.inl ((2,10),(2,4),C8RimCover.word 4 5 6 7 8 9 10 2),.inl ((7,12),(2,4),C8RimCover.word 4 5 6 7 12 0 1 2)]),
  ([(4,12),(3,7),(0,10)],[.inl ((4,12),(3,7),C8RimCover.word 3 4 12 11 10 9 8 7),.inl ((4,12),(0,10),C8RimCover.word 0 1 2 3 4 12 11 10),.inl ((3,7),(0,10),C8RimCover.word 0 1 2 3 7 8 9 10)]),
  ([(3,11),(0,8),(6,8)],[.inl ((3,11),(0,8),C8RimCover.word 0 1 2 3 11 10 9 8),.inl ((3,11),(6,8),C8RimCover.word 3 4 5 6 8 9 10 11),.inl ((0,8),(6,8),C8RimCover.word 0 1 2 3 4 5 6 8)]),
  ([(4,8),(1,5),(1,11)],[.inl ((4,8),(1,5),C8RimCover.word 1 2 3 4 8 7 6 5),.inl ((4,8),(1,11),C8RimCover.word 1 2 3 4 8 9 10 11),.inl ((1,5),(1,11),C8RimCover.word 5 6 7 8 9 10 11 1)]),
  ([(5,9),(2,6),(2,12)],[.inl ((5,9),(2,6),C8RimCover.word 2 3 4 5 9 8 7 6),.inl ((5,9),(2,12),C8RimCover.word 2 3 4 5 9 10 11 12),.inl ((2,6),(2,12),C8RimCover.word 6 7 8 9 10 11 12 2)]),
  ([(0,9),(6,10),(0,3)],[.inl ((0,9),(6,10),C8RimCover.word 6 7 8 9 0 12 11 10),.inl ((0,9),(0,3),C8RimCover.word 3 4 5 6 7 8 9 0),.inl ((6,10),(0,3),C8RimCover.word 3 4 5 6 10 11 12 0)]),
  ([(1,10),(1,4)],[.inl ((1,10),(1,4),C8RimCover.word 4 5 6 7 8 9 10 1)]),
  ([(8,11),(2,11)],[.inl ((8,11),(2,11),C8RimCover.word 2 3 4 5 6 7 8 11)]),
  ([(9,12)],[]),
  ([(4,6)],[]),
  ([(3,5)],[]),
  ([(5,7)],[]),
  ([(10,12)],[]),
  ([(8,10)],[]),
  ([(7,9)],[]),
  ([(1,12)],[]),
  ([(0,11)],[]),
  ([(0,2)],[]),
]⟩
private theorem check2 : C8AdaptiveRimCover.Checked p2 cover2 31 := by
  constructor <;> decide +kernel

private def p3 : List (Fin 13) := [0,2,11]
private def cover3 : C8AdaptiveRimCover.Plan 13 := ⟨[⟨2,11,(0,5),3,false,false⟩,⟨2,11,(0,8),2,true,true⟩,⟨2,11,(1,4),2,false,false⟩,⟨0,2,(1,6),1,false,false⟩,⟨0,2,(1,9),4,true,true⟩,⟨2,11,(2,6),0,false,true⟩,⟨2,11,(3,7),1,false,true⟩,⟨2,11,(4,8),2,false,true⟩,⟨0,11,(4,12),4,false,false⟩,⟨2,11,(5,9),3,false,true⟩,⟨2,11,(6,10),4,false,true⟩,⟨2,11,(7,11),5,false,false⟩,⟨0,11,(7,12),1,true,true⟩,⟨2,11,(9,12),3,true,true⟩],[
  ([(2,12),(8,12)],[.inl ((2,12),(8,12),C8RimCover.word 2 3 4 5 6 7 8 12)]),
  ([(1,11),(1,5)],[.inl ((1,11),(1,5),C8RimCover.word 5 6 7 8 9 10 11 1)]),
  ([(0,3),(0,9),(2,5)],[.inl ((0,3),(0,9),C8RimCover.word 3 4 5 6 7 8 9 0),.inr ((0,3),(2,5),C8AdaptiveRow.word 2 5 4 3 0 12 11),.inl ((0,9),(2,5),C8RimCover.word 0 1 2 5 6 7 8 9)]),
  ([(0,10),(0,4),(8,11)],[.inl ((0,10),(0,4),C8RimCover.word 4 5 6 7 8 9 10 0),.inr ((0,10),(8,11),C8AdaptiveRow.word 2 1 0 10 9 8 11),.inl ((0,4),(8,11),C8RimCover.word 4 5 6 7 8 11 12 0)]),
  ([(6,8),(2,7),(3,11)],[.inr ((6,8),(2,7),C8AdaptiveRow.word 2 7 6 8 9 10 11),.inl ((6,8),(3,11),C8RimCover.word 3 4 5 6 8 9 10 11),.inr ((2,7),(3,11),C8AdaptiveRow.word 2 7 6 5 4 3 11)]),
  ([(5,7),(6,11),(2,10)],[.inr ((5,7),(6,11),C8AdaptiveRow.word 2 3 4 5 7 6 11),.inl ((5,7),(2,10),C8RimCover.word 2 3 4 5 7 8 9 10),.inr ((6,11),(2,10),C8AdaptiveRow.word 2 10 9 8 7 6 11)]),
  ([(0,11),(5,10)],[.inl ((0,11),(5,10),C8RimCover.word 0 1 2 3 4 5 10 11)]),
  ([(4,6),(6,9)],[.inr ((4,6),(6,9),C8AdaptiveRow.word 2 3 4 6 9 10 11)]),
  ([(1,12),(4,9)],[.inl ((1,12),(4,9),C8RimCover.word 1 2 3 4 9 10 11 12)]),
  ([(0,2),(3,8)],[.inl ((0,2),(3,8),C8RimCover.word 2 3 8 9 10 11 12 0)]),
  ([(7,9),(3,6)],[.inr ((7,9),(3,6),C8AdaptiveRow.word 2 3 6 7 9 10 11)]),
  ([(3,5),(5,8)],[.inr ((3,5),(5,8),C8AdaptiveRow.word 2 3 5 8 9 10 11)]),
  ([(8,10),(4,7)],[.inr ((8,10),(4,7),C8AdaptiveRow.word 2 3 4 7 8 10 11)]),
  ([(2,11),(7,10)],[.inl ((2,11),(7,10),C8RimCover.word 2 3 4 5 6 7 10 11)]),
  ([(2,4),(1,3)],[.inr ((2,4),(1,3),C8AdaptiveRow.word 2 4 3 1 0 12 11)]),
  ([(1,10),(3,12)],[.inr ((1,10),(3,12),C8AdaptiveRow.word 0 1 10 11 12 3 2)]),
  ([(9,11),(10,12)],[.inr ((9,11),(10,12),C8AdaptiveRow.word 2 1 0 12 10 9 11)]),
]⟩
private theorem check3 : C8AdaptiveRimCover.Checked p3 cover3 31 := by
  constructor <;> decide +kernel

private def p4 : List (Fin 13) := [0,3,5]
private def cover4 : C8AdaptiveRimCover.Plan 13 := ⟨[⟨0,3,(0,8),0,false,false⟩,⟨0,5,(0,10),0,false,false⟩,⟨0,5,(1,9),1,false,false⟩,⟨0,3,(1,10),3,true,true⟩,⟨0,5,(1,12),1,true,true⟩,⟨0,3,(2,6),2,false,false⟩,⟨0,5,(2,11),2,true,true⟩,⟨0,5,(3,7),3,false,false⟩,⟨0,3,(3,8),5,true,false⟩,⟨0,5,(4,6),4,false,false⟩,⟨3,5,(4,9),1,false,false⟩,⟨3,5,(4,12),4,true,true⟩,⟨0,5,(5,8),5,true,false⟩,⟨0,3,(5,10),3,true,false⟩,⟨0,5,(6,9),4,true,false⟩,⟨0,3,(6,11),2,true,false⟩,⟨0,5,(7,10),3,true,false⟩,⟨0,3,(7,12),1,true,false⟩,⟨0,5,(8,11),2,true,false⟩,⟨0,5,(9,12),1,true,false⟩],[
  ([(1,3)],[]),
  ([(0,4),(4,7)],[.inl ((0,4),(4,7),C8RimCover.word 7 8 9 10 11 12 0 4)]),
  ([(0,2),(2,7)],[.inl ((0,2),(2,7),C8RimCover.word 7 8 9 10 11 12 0 2)]),
  ([(2,4),(2,10)],[.inl ((2,4),(2,10),C8RimCover.word 4 5 6 7 8 9 10 2)]),
  ([(3,5),(3,11)],[.inl ((3,5),(3,11),C8RimCover.word 5 6 7 8 9 10 11 3)]),
  ([(5,7),(0,5)],[.inl ((5,7),(0,5),C8RimCover.word 7 8 9 10 11 12 0 5)]),
  ([(0,11),(1,6)],[.inl ((0,11),(1,6),C8RimCover.word 0 1 6 7 8 9 10 11)]),
  ([(10,12)],[]),
  ([(9,11)],[]),
  ([(6,8)],[]),
  ([(8,10)],[]),
  ([(7,9)],[]),
  ([(1,5),(1,11),(4,8)],[.inl ((1,5),(1,11),C8RimCover.word 5 6 7 8 9 10 11 1),.inl ((1,5),(4,8),C8RimCover.word 1 2 3 4 8 7 6 5),.inl ((1,11),(4,8),C8RimCover.word 1 2 3 4 8 9 10 11)]),
  ([(3,12),(3,6),(0,9)],[.inl ((3,12),(3,6),C8RimCover.word 6 7 8 9 10 11 12 3),.inl ((3,12),(0,9),C8RimCover.word 0 1 2 3 12 11 10 9),.inl ((3,6),(0,9),C8RimCover.word 0 1 2 3 6 7 8 9)]),
  ([(0,3),(5,9),(8,12)],[.inl ((0,3),(5,9),C8RimCover.word 3 4 5 9 10 11 12 0),.inl ((0,3),(8,12),C8RimCover.word 3 4 5 6 7 8 12 0),.inl ((5,9),(8,12),C8RimCover.word 5 6 7 8 12 11 10 9)]),
  ([(1,4),(7,11)],[.inl ((1,4),(7,11),C8RimCover.word 4 5 6 7 11 12 0 1)]),
  ([(2,5),(6,10)],[.inl ((2,5),(6,10),C8RimCover.word 5 6 10 11 12 0 1 2)]),
  ([(2,12)],[]),
]⟩
private theorem check4 : C8AdaptiveRimCover.Checked p4 cover4 31 := by
  constructor <;> decide +kernel

private def p5 : List (Fin 13) := [0,3,8]
private def cover5 : C8AdaptiveRimCover.Plan 13 := ⟨[⟨3,8,(0,3),0,false,false⟩,⟨0,3,(0,8),0,false,false⟩,⟨3,8,(0,10),3,true,false⟩,⟨0,8,(1,4),1,false,true⟩,⟨3,8,(1,5),2,true,true⟩,⟨0,3,(1,10),3,true,true⟩,⟨3,8,(1,11),2,true,false⟩,⟨0,8,(1,12),1,false,false⟩,⟨3,8,(2,4),1,true,true⟩,⟨0,8,(2,5),2,false,true⟩,⟨0,3,(2,6),2,false,false⟩,⟨0,8,(2,11),2,false,false⟩,⟨3,8,(2,12),1,true,false⟩,⟨0,8,(3,6),3,false,true⟩,⟨0,3,(3,8),5,true,false⟩,⟨0,8,(4,7),4,false,true⟩,⟨0,8,(4,9),4,false,false⟩,⟨3,8,(4,12),1,false,false⟩,⟨0,8,(5,8),5,false,false⟩,⟨0,3,(5,10),3,true,false⟩,⟨3,8,(6,10),3,false,false⟩,⟨0,3,(6,11),2,true,false⟩,⟨3,8,(7,9),4,false,false⟩,⟨3,8,(7,12),4,true,true⟩,⟨3,8,(8,11),5,true,false⟩,⟨3,8,(9,12),4,true,false⟩],[
  ([(1,3),(1,9)],[.inl ((1,3),(1,9),C8RimCover.word 3 4 5 6 7 8 9 1)]),
  ([(0,2),(2,7)],[.inl ((0,2),(2,7),C8RimCover.word 7 8 9 10 11 12 0 2)]),
  ([(4,6),(3,11)],[.inl ((4,6),(3,11),C8RimCover.word 3 4 6 7 8 9 10 11)]),
  ([(8,12),(5,9)],[.inl ((8,12),(5,9),C8RimCover.word 5 6 7 8 12 11 10 9)]),
  ([(3,5),(2,10)],[.inl ((3,5),(2,10),C8RimCover.word 2 3 5 6 7 8 9 10)]),
  ([(5,7),(0,5)],[.inl ((5,7),(0,5),C8RimCover.word 7 8 9 10 11 12 0 5)]),
  ([(7,11),(4,8)],[.inl ((7,11),(4,8),C8RimCover.word 4 5 6 7 11 10 9 8)]),
  ([(0,11),(1,6)],[.inl ((0,11),(1,6),C8RimCover.word 0 1 6 7 8 9 10 11)]),
  ([(10,12)],[]),
  ([(8,10)],[]),
  ([(6,8)],[]),
  ([(9,11)],[]),
  ([(0,9),(3,12),(6,9)],[.inl ((0,9),(3,12),C8RimCover.word 0 1 2 3 12 11 10 9),.inl ((0,9),(6,9),C8RimCover.word 0 1 2 3 4 5 6 9),.inl ((3,12),(6,9),C8RimCover.word 3 4 5 6 9 10 11 12)]),
  ([(3,7),(7,10),(0,4)],[.inl ((3,7),(7,10),C8RimCover.word 10 11 12 0 1 2 3 7),.inl ((3,7),(0,4),C8RimCover.word 0 1 2 3 7 6 5 4),.inl ((7,10),(0,4),C8RimCover.word 4 5 6 7 10 11 12 0)]),
]⟩
private theorem check5 : C8AdaptiveRimCover.Checked p5 cover5 31 := by
  constructor <;> decide +kernel

private def p6 : List (Fin 13) := [0,3,11]
private def cover6 : C8AdaptiveRimCover.Plan 13 := ⟨[⟨0,3,(0,8),0,false,false⟩,⟨3,11,(0,9),3,true,true⟩,⟨3,11,(1,5),2,false,false⟩,⟨0,3,(1,10),3,true,true⟩,⟨3,11,(2,4),1,false,false⟩,⟨0,3,(2,6),2,false,false⟩,⟨3,11,(2,7),1,true,true⟩,⟨3,11,(3,6),0,false,true⟩,⟨0,3,(3,8),5,true,false⟩,⟨3,11,(4,7),1,false,true⟩,⟨0,3,(4,9),4,true,false⟩,⟨0,11,(4,12),4,false,false⟩,⟨3,11,(5,8),2,false,true⟩,⟨0,3,(5,10),3,true,false⟩,⟨3,11,(6,9),3,false,true⟩,⟨0,3,(6,11),2,true,false⟩,⟨3,11,(7,10),4,false,true⟩,⟨3,11,(7,12),4,false,false⟩,⟨3,11,(8,11),5,false,false⟩,⟨3,11,(10,12),4,true,true⟩],[
  ([(0,2)],[]),
  ([(1,3),(1,9)],[.inl ((1,3),(1,9),C8RimCover.word 3 4 5 6 7 8 9 1)]),
  ([(1,12),(1,6)],[.inl ((1,12),(1,6),C8RimCover.word 6 7 8 9 10 11 12 1)]),
  ([(0,11),(0,5)],[.inl ((0,11),(0,5),C8RimCover.word 5 6 7 8 9 10 11 0)]),
  ([(3,12),(9,12)],[.inl ((3,12),(9,12),C8RimCover.word 3 4 5 6 7 8 9 12)]),
  ([(9,11),(3,11)],[.inl ((9,11),(3,11),C8RimCover.word 3 4 5 6 7 8 9 11)]),
  ([(5,7),(2,10)],[.inl ((5,7),(2,10),C8RimCover.word 2 3 4 5 7 8 9 10)]),
  ([(4,6)],[]),
  ([(8,10)],[]),
  ([(7,9)],[]),
  ([(3,5)],[]),
  ([(6,8)],[]),
  ([(0,4),(0,10),(3,7)],[.inl ((0,4),(0,10),C8RimCover.word 4 5 6 7 8 9 10 0),.inl ((0,4),(3,7),C8RimCover.word 0 1 2 3 7 6 5 4),.inl ((0,10),(3,7),C8RimCover.word 0 1 2 3 7 8 9 10)]),
  ([(2,11),(2,5),(8,12)],[.inl ((2,11),(2,5),C8RimCover.word 5 6 7 8 9 10 11 2),.inl ((2,11),(8,12),C8RimCover.word 8 9 10 11 2 1 0 12),.inl ((2,5),(8,12),C8RimCover.word 5 6 7 8 12 0 1 2)]),
  ([(1,11),(4,8),(7,11)],[.inl ((1,11),(4,8),C8RimCover.word 1 2 3 4 8 9 10 11),.inl ((1,11),(7,11),C8RimCover.word 1 2 3 4 5 6 7 11),.inl ((4,8),(7,11),C8RimCover.word 4 5 6 7 11 10 9 8)]),
  ([(2,12),(5,9)],[.inl ((2,12),(5,9),C8RimCover.word 2 3 4 5 9 10 11 12)]),
  ([(0,3),(6,10)],[.inl ((0,3),(6,10),C8RimCover.word 3 4 5 6 10 11 12 0)]),
  ([(1,4)],[]),
]⟩
private theorem check6 : C8AdaptiveRimCover.Checked p6 cover6 31 := by
  constructor <;> decide +kernel

private def p12 : List (Fin 13) := [0,8,10]
private def cover12 : C8AdaptiveRimCover.Plan 13 := ⟨[⟨0,8,(0,3),0,false,true⟩,⟨0,10,(0,5),0,false,true⟩,⟨0,8,(1,4),1,false,true⟩,⟨0,10,(1,6),1,false,true⟩,⟨8,10,(1,9),1,false,false⟩,⟨0,8,(1,12),1,false,false⟩,⟨0,8,(2,5),2,false,true⟩,⟨0,10,(2,7),2,false,true⟩,⟨0,8,(2,11),2,false,false⟩,⟨0,8,(3,6),3,false,true⟩,⟨0,10,(3,8),3,false,true⟩,⟨0,10,(3,12),3,false,false⟩,⟨0,8,(4,7),4,false,true⟩,⟨8,10,(4,9),4,true,true⟩,⟨0,8,(4,12),1,true,true⟩,⟨0,8,(5,8),5,false,false⟩,⟨0,10,(5,10),5,false,false⟩,⟨0,8,(6,10),3,true,true⟩,⟨0,8,(7,9),4,true,true⟩,⟨0,10,(7,11),2,true,true⟩],[
  ([(0,8),(3,11),(5,7)],[.inl ((0,8),(3,11),C8RimCover.word 0 1 2 3 11 10 9 8),.inl ((0,8),(5,7),C8RimCover.word 0 1 2 3 4 5 7 8),.inl ((3,11),(5,7),C8RimCover.word 3 4 5 7 8 9 10 11)]),
  ([(6,11),(3,7),(0,10)],[.inl ((6,11),(3,7),C8RimCover.word 6 7 3 2 1 0 12 11),.inl ((6,11),(0,10),C8RimCover.word 6 7 8 9 10 0 12 11),.inl ((3,7),(0,10),C8RimCover.word 0 1 2 3 7 8 9 10)]),
  ([(2,10),(7,12),(4,6)],[.inl ((2,10),(7,12),C8RimCover.word 7 8 9 10 2 1 0 12),.inl ((2,10),(4,6),C8RimCover.word 2 3 4 6 7 8 9 10),.inl ((7,12),(4,6),C8RimCover.word 6 7 12 0 1 2 3 4)]),
  ([(2,6),(5,9),(9,12)],[.inl ((2,6),(5,9),C8RimCover.word 2 3 4 5 9 8 7 6),.inl ((2,6),(9,12),C8RimCover.word 6 7 8 9 12 0 1 2),.inl ((5,9),(9,12),C8RimCover.word 12 0 1 2 3 4 5 9)]),
  ([(1,5),(4,8),(1,11)],[.inl ((1,5),(4,8),C8RimCover.word 1 2 3 4 8 7 6 5),.inl ((1,5),(1,11),C8RimCover.word 5 6 7 8 9 10 11 1),.inl ((4,8),(1,11),C8RimCover.word 1 2 3 4 8 9 10 11)]),
  ([(0,4),(1,10),(7,10)],[.inl ((0,4),(1,10),C8RimCover.word 1 2 3 4 0 12 11 10),.inl ((0,4),(7,10),C8RimCover.word 4 5 6 7 10 11 12 0),.inl ((1,10),(7,10),C8RimCover.word 1 2 3 4 5 6 7 10)]),
  ([(0,9),(6,9)],[.inl ((0,9),(6,9),C8RimCover.word 0 1 2 3 4 5 6 9)]),
  ([(2,12),(8,12)],[.inl ((2,12),(8,12),C8RimCover.word 2 3 4 5 6 7 8 12)]),
  ([(10,12)],[]),
  ([(6,8)],[]),
  ([(3,5)],[]),
  ([(8,10)],[]),
  ([(1,3)],[]),
  ([(0,2)],[]),
  ([(0,11)],[]),
  ([(2,4)],[]),
  ([(8,11)],[]),
  ([(9,11)],[]),
]⟩
private theorem check12 : C8AdaptiveRimCover.Checked p12 cover12 31 := by
  constructor <;> decide +kernel

private def p13 : List (Fin 13) := [0,8,11]
private def cover13 : C8AdaptiveRimCover.Plan 13 := ⟨[⟨0,8,(0,3),0,false,true⟩,⟨8,11,(0,5),3,true,false⟩,⟨0,8,(1,4),1,false,true⟩,⟨8,11,(1,6),2,true,false⟩,⟨8,11,(1,10),2,false,false⟩,⟨0,8,(1,12),1,false,false⟩,⟨0,8,(2,5),2,false,true⟩,⟨8,11,(2,7),1,true,false⟩,⟨0,8,(2,11),2,false,false⟩,⟨0,8,(3,6),3,false,true⟩,⟨8,11,(3,8),0,false,false⟩,⟨8,11,(3,11),5,true,false⟩,⟨0,8,(4,7),4,false,true⟩,⟨0,8,(4,9),4,false,false⟩,⟨8,11,(4,12),4,true,false⟩,⟨0,8,(5,8),5,false,false⟩,⟨8,11,(5,9),3,true,true⟩,⟨0,8,(6,10),3,true,true⟩,⟨0,8,(7,9),4,true,true⟩,⟨0,11,(7,12),1,true,true⟩],[
  ([(9,11)],[]),
  ([(10,12),(5,10)],[.inl ((10,12),(5,10),C8RimCover.word 12 0 1 2 3 4 5 10)]),
  ([(8,10),(2,10)],[.inl ((8,10),(2,10),C8RimCover.word 2 3 4 5 6 7 8 10)]),
  ([(0,11),(6,11)],[.inl ((0,11),(6,11),C8RimCover.word 0 1 2 3 4 5 6 11)]),
  ([(0,2),(0,8)],[.inl ((0,2),(0,8),C8RimCover.word 2 3 4 5 6 7 8 0)]),
  ([(8,12),(2,12)],[.inl ((8,12),(2,12),C8RimCover.word 2 3 4 5 6 7 8 12)]),
  ([(4,6),(1,9)],[.inl ((4,6),(1,9),C8RimCover.word 1 2 3 4 6 7 8 9)]),
  ([(2,4)],[]),
  ([(6,8)],[]),
  ([(5,7)],[]),
  ([(1,3)],[]),
  ([(3,5)],[]),
  ([(7,11),(1,11),(4,8)],[.inl ((7,11),(1,11),C8RimCover.word 1 2 3 4 5 6 7 11),.inl ((7,11),(4,8),C8RimCover.word 4 5 6 7 11 10 9 8),.inl ((1,11),(4,8),C8RimCover.word 1 2 3 4 8 9 10 11)]),
  ([(0,9),(3,12),(6,9)],[.inl ((0,9),(3,12),C8RimCover.word 0 1 2 3 12 11 10 9),.inl ((0,9),(6,9),C8RimCover.word 0 1 2 3 4 5 6 9),.inl ((3,12),(6,9),C8RimCover.word 3 4 5 6 9 10 11 12)]),
  ([(1,5),(8,11)],[.inl ((1,5),(8,11),C8RimCover.word 5 6 7 8 11 12 0 1)]),
  ([(2,6),(7,10)],[.inl ((2,6),(7,10),C8RimCover.word 6 7 10 11 12 0 1 2)]),
  ([(9,12),(3,7),(0,4)],[.inl ((9,12),(3,7),C8RimCover.word 7 8 9 12 0 1 2 3),.inl ((9,12),(0,4),C8RimCover.word 4 5 6 7 8 9 12 0),.inl ((3,7),(0,4),C8RimCover.word 0 1 2 3 7 6 5 4)]),
  ([(0,10)],[]),
]⟩
private theorem check13 : C8AdaptiveRimCover.Checked p13 cover13 31 := by
  constructor <;> decide +kernel

private def p14 : List (Fin 13) := [0,9,11]
private def cover14 : C8AdaptiveRimCover.Plan 13 := ⟨[⟨0,9,(0,4),0,false,true⟩,⟨0,9,(1,5),1,false,true⟩,⟨0,9,(2,6),2,false,true⟩,⟨9,11,(2,10),1,false,false⟩,⟨0,9,(2,12),2,false,false⟩,⟨0,9,(3,7),3,false,true⟩,⟨0,9,(3,11),3,false,false⟩,⟨0,9,(4,8),4,false,true⟩,⟨0,11,(4,12),4,false,false⟩,⟨0,9,(5,9),5,false,false⟩,⟨9,11,(5,10),4,true,true⟩,⟨0,9,(6,11),2,true,true⟩,⟨0,9,(7,10),3,true,true⟩,⟨0,11,(7,12),1,true,true⟩],[
  ([(9,12),(3,12)],[.inl ((9,12),(3,12),C8RimCover.word 3 4 5 6 7 8 9 12)]),
  ([(0,10),(6,10)],[.inl ((0,10),(6,10),C8RimCover.word 0 1 2 3 4 5 6 10)]),
  ([(8,11),(2,11),(4,9)],[.inl ((8,11),(2,11),C8RimCover.word 2 3 4 5 6 7 8 11),.inl ((8,11),(4,9),C8RimCover.word 4 5 6 7 8 11 10 9),.inr ((2,11),(4,9),C8AdaptiveRow.word 0 12 11 2 3 4 9)]),
  ([(1,11),(7,11),(0,3)],[.inl ((1,11),(7,11),C8RimCover.word 1 2 3 4 5 6 7 11),.inr ((1,11),(0,3),C8AdaptiveRow.word 0 3 2 1 11 10 9),.inl ((7,11),(0,3),C8RimCover.word 3 4 5 6 7 11 12 0)]),
  ([(0,11),(3,8),(0,5)],[.inl ((0,11),(3,8),C8RimCover.word 0 1 2 3 8 9 10 11),.inl ((0,11),(0,5),C8RimCover.word 5 6 7 8 9 10 11 0),.inl ((3,8),(0,5),C8RimCover.word 0 1 2 3 8 7 6 5)]),
  ([(10,12),(2,7)],[.inl ((10,12),(2,7),C8RimCover.word 7 8 9 10 12 0 1 2)]),
  ([(9,11),(1,6)],[.inl ((9,11),(1,6),C8RimCover.word 6 7 8 9 11 12 0 1)]),
  ([(1,12),(8,10)],[.inr ((1,12),(8,10),C8AdaptiveRow.word 0 1 12 11 10 8 9)]),
  ([(5,7),(2,5)],[.inr ((5,7),(2,5),C8AdaptiveRow.word 0 1 2 5 7 8 9)]),
  ([(3,5),(0,8),(6,9)],[.inl ((3,5),(0,8),C8RimCover.word 0 1 2 3 5 6 7 8),.inr ((3,5),(6,9),C8AdaptiveRow.word 0 1 2 3 5 6 9),.inl ((0,8),(6,9),C8RimCover.word 6 7 8 0 12 11 10 9)]),
  ([(4,6),(1,9)],[.inl ((4,6),(1,9),C8RimCover.word 1 2 3 4 6 7 8 9)]),
  ([(6,8),(3,6)],[.inr ((6,8),(3,6),C8AdaptiveRow.word 0 1 2 3 6 8 9)]),
  ([(2,4),(5,8)],[.inr ((2,4),(5,8),C8AdaptiveRow.word 0 1 2 4 5 8 9)]),
  ([(1,3),(4,7)],[.inr ((1,3),(4,7),C8AdaptiveRow.word 0 1 3 4 7 8 9)]),
  ([(0,9),(1,4)],[.inl ((0,9),(1,4),C8RimCover.word 0 1 4 5 6 7 8 9)]),
  ([(0,2),(1,10)],[.inr ((0,2),(1,10),C8AdaptiveRow.word 9 10 1 2 0 12 11)]),
  ([(7,9),(8,12)],[.inr ((7,9),(8,12),C8AdaptiveRow.word 0 12 8 7 9 10 11)]),
]⟩
private theorem check14 : C8AdaptiveRimCover.Checked p14 cover14 31 := by
  constructor <;> decide +kernel

private def cells : List (Cell sharedRows13 31) := [
  .unique ⟨p0,cover0,check0⟩,
  .unique ⟨p1,cover1,check1⟩,
  .unique ⟨p2,cover2,check2⟩,
  .unique ⟨p3,cover3,check3⟩,
  .unique ⟨p4,cover4,check4⟩,
  .unique ⟨p5,cover5,check5⟩,
  .unique ⟨p6,cover6,check6⟩,
  .shared ⟨[0,4,8],[⟨0,8,(1,4),1,false,true⟩,⟨4,8,(2,5),2,true,true⟩,⟨0,8,(3,6),3,false,true⟩,⟨4,8,(7,10),3,false,false⟩,⟨0,4,(1,11),2,true,true⟩,⟨0,4,(7,11),2,true,false⟩,⟨0,4,(4,8),5,true,false⟩,⟨0,8,(1,12),1,false,false⟩,⟨4,8,(1,6),3,true,true⟩,⟨0,8,(4,9),4,false,false⟩,⟨0,8,(4,7),4,false,true⟩,⟨4,8,(3,12),1,true,false⟩,⟨4,8,(0,9),4,true,false⟩,⟨0,8,(5,8),5,false,false⟩,⟨4,8,(2,11),2,true,false⟩,⟨4,8,(8,12),5,true,false⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,4,9],[⟨4,9,(0,10),4,true,false⟩,⟨4,9,(1,4),0,false,false⟩,⟨4,9,(3,5),1,true,true⟩,⟨0,4,(3,6),3,false,false⟩,⟨0,9,(7,10),3,true,true⟩,⟨4,9,(8,10),4,false,false⟩,⟨0,4,(2,10),3,true,true⟩,⟨4,9,(9,12),5,true,false⟩,⟨0,9,(1,5),1,false,true⟩,⟨4,9,(0,3),1,true,false⟩,⟨0,4,(6,10),3,true,false⟩,⟨0,9,(3,7),3,false,true⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,5,8],[⟨0,5,(0,10),0,false,false⟩,⟨0,8,(1,4),1,false,true⟩,⟨0,8,(2,5),2,false,true⟩,⟨0,8,(3,6),3,false,true⟩,⟨0,5,(4,6),4,false,false⟩,⟨0,5,(7,10),3,true,false⟩,⟨0,5,(8,11),2,true,false⟩,⟨0,8,(7,9),4,true,true⟩,⟨5,8,(1,9),4,true,false⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,5,9],[⟨0,5,(0,10),0,false,false⟩,⟨5,9,(3,6),2,true,true⟩,⟨0,5,(4,6),4,false,false⟩,⟨0,9,(7,10),3,true,true⟩,⟨5,9,(8,11),3,false,false⟩,⟨0,5,(9,12),1,true,false⟩,⟨5,9,(1,5),0,false,false⟩,⟨0,9,(2,12),2,false,false⟩,⟨0,9,(2,6),2,false,true⟩,⟨0,9,(5,9),5,false,false⟩,⟨0,5,(6,9),4,true,false⟩,⟨5,9,(0,4),1,true,false⟩,⟨5,9,(1,10),4,true,false⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,5,10],[⟨5,10,(0,10),5,true,false⟩,⟨5,10,(1,4),1,true,false⟩,⟨5,10,(2,5),0,false,false⟩,⟨5,10,(4,6),1,true,true⟩,⟨0,5,(7,10),3,true,false⟩,⟨0,5,(8,11),2,true,false⟩,⟨0,5,(1,12),1,true,true⟩,⟨5,10,(1,6),1,false,false⟩,⟨0,10,(4,9),4,false,true⟩,⟨0,5,(5,8),5,true,false⟩,⟨0,5,(2,11),2,true,true⟩,⟨5,10,(8,12),3,false,false⟩],by constructor <;> decide +kernel⟩,
  .unique ⟨p12,cover12,check12⟩,
  .unique ⟨p13,cover13,check13⟩,
  .unique ⟨p14,cover14,check14⟩,
]
private theorem allProfiles : C8FastRimProfiles.normalized 13 3=cells.map profile := by decide +kernel

theorem bound13At3 {n : Nat} (G : Graph n) (f : Fin 13 → Fin n) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast 14) (avoid : ¬ContainsExact G 8) (x : Fin n)
    (away : ∀ i,x≠f i) (hits : 3≤G.neighbourCountOn f x) : (G.induced f).edgeCount≤31 :=
  actual G f (by decide) once rim longest avoid x away (by decide) hits
    sharedRows13 sharedCheck13 cells (allProfiles ▸ List.Subset.refl _)

#print axioms bound13At3
end Erdos556External.C8MixedRimCover
