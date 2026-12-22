module
import all C8MixedRimCover
import all C8SharedRim12

/-! Christian Hissibini, private. Checked attachment certificate schedule. -/
namespace Erdos556External.C8MixedRimCover
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def p0 : List (Fin 12) := [0,2,4]
private def cover0 : C8AdaptiveRimCover.Plan 12 := ⟨[⟨0,4,(0,9),0,false,false⟩,⟨0,4,(1,10),2,true,true⟩,⟨0,4,(3,6),3,false,false⟩,⟨0,4,(4,7),5,true,false⟩,⟨0,4,(5,8),4,true,false⟩,⟨0,4,(6,9),3,true,false⟩,⟨0,4,(7,10),2,true,false⟩,⟨0,4,(8,11),1,true,false⟩],[
  ([(0,3)],[]),
  ([(1,4)],[]),
  ([(2,5),(2,11)],[.inl ((2,5),(2,11),C8RimCover.word 5 6 7 8 9 10 11 2)]),
  ([(0,2),(3,9),(1,7),(2,6),(6,10),(4,8)],[.inr ((0,2),(3,9),C8AdaptiveRow.word 2 0 11 10 9 3 4),.inl ((0,2),(1,7),C8RimCover.word 0 1 7 6 5 4 3 2),.inl ((0,2),(2,6),C8RimCover.word 6 7 8 9 10 11 0 2),.inl ((0,2),(6,10),C8RimCover.word 2 3 4 5 6 10 11 0),.inl ((0,2),(4,8),C8RimCover.word 2 3 4 8 9 10 11 0),.inr ((3,9),(1,7),C8AdaptiveRow.word 0 1 7 8 9 3 2),.inr ((3,9),(2,6),C8AdaptiveRow.word 2 6 7 8 9 3 4),.inr ((3,9),(6,10),C8AdaptiveRow.word 2 3 9 10 6 5 4),.inr ((3,9),(4,8),C8AdaptiveRow.word 0 1 2 3 9 8 4),.inr ((1,7),(2,6),C8AdaptiveRow.word 0 1 7 6 2 3 4),.inr ((1,7),(6,10),C8AdaptiveRow.word 0 11 10 6 7 1 2),.inr ((1,7),(4,8),C8AdaptiveRow.word 0 1 7 8 4 3 2),.inr ((2,6),(6,10),C8AdaptiveRow.word 0 11 10 6 2 3 4),.inr ((2,6),(4,8),C8AdaptiveRow.word 0 1 2 6 7 8 4),.inr ((6,10),(4,8),C8AdaptiveRow.word 0 11 10 6 7 8 4)]),
  ([(2,4),(5,9),(1,9),(7,11),(2,8)],[.inl ((2,4),(5,9),C8RimCover.word 4 5 9 10 11 0 1 2),.inl ((2,4),(1,9),C8RimCover.word 1 2 4 5 6 7 8 9),.inl ((2,4),(7,11),C8RimCover.word 4 5 6 7 11 0 1 2),.inr ((2,4),(2,8),C8AdaptiveRow.word 0 11 10 9 8 2 4),.inr ((5,9),(1,9),C8AdaptiveRow.word 0 1 9 5 4 3 2),.inr ((5,9),(7,11),C8AdaptiveRow.word 0 11 7 8 9 5 4),.inr ((5,9),(2,8),C8AdaptiveRow.word 0 1 2 8 9 5 4),.inr ((1,9),(7,11),C8AdaptiveRow.word 0 11 7 8 9 1 2),.inr ((1,9),(2,8),C8AdaptiveRow.word 0 1 9 8 2 3 4),.inr ((7,11),(2,8),C8AdaptiveRow.word 0 11 7 8 2 3 4)]),
  ([(1,3),(3,7),(2,10),(5,11),(0,8)],[.inl ((1,3),(3,7),C8RimCover.word 7 8 9 10 11 0 1 3),.inr ((1,3),(2,10),C8AdaptiveRow.word 0 11 10 2 1 3 4),.inr ((1,3),(5,11),C8AdaptiveRow.word 0 11 5 4 3 1 2),.inl ((1,3),(0,8),C8RimCover.word 0 1 3 4 5 6 7 8),.inr ((3,7),(2,10),C8AdaptiveRow.word 2 10 9 8 7 3 4),.inl ((3,7),(5,11),C8RimCover.word 3 4 5 11 10 9 8 7),.inr ((3,7),(0,8),C8AdaptiveRow.word 2 1 0 8 7 3 4),.inr ((2,10),(5,11),C8AdaptiveRow.word 0 1 2 10 11 5 4),.inr ((2,10),(0,8),C8AdaptiveRow.word 0 8 9 10 2 3 4),.inr ((5,11),(0,8),C8AdaptiveRow.word 0 8 9 10 11 5 4)]),
  ([(3,5),(0,6),(4,10),(1,11)],[.inr ((3,5),(0,6),C8AdaptiveRow.word 2 1 0 6 5 3 4),.inl ((3,5),(4,10),C8RimCover.word 3 4 10 9 8 7 6 5),.inr ((3,5),(1,11),C8AdaptiveRow.word 0 11 1 2 3 5 4),.inr ((0,6),(4,10),C8AdaptiveRow.word 0 6 7 8 9 10 4),.inl ((0,6),(1,11),C8RimCover.word 0 1 11 10 9 8 7 6),.inr ((4,10),(1,11),C8AdaptiveRow.word 0 1 11 10 4 3 2)]),
  ([(6,8),(4,6),(3,11),(1,5),(0,10),(8,10)],[.inr ((6,8),(4,6),C8AdaptiveRow.word 0 11 10 9 8 6 4),.inl ((6,8),(3,11),C8RimCover.word 3 4 5 6 8 9 10 11),.inl ((6,8),(1,5),C8RimCover.word 5 6 8 9 10 11 0 1),.inr ((6,8),(0,10),C8AdaptiveRow.word 0 10 9 8 6 5 4),.inr ((6,8),(8,10),C8AdaptiveRow.word 0 11 10 8 6 5 4),.inl ((4,6),(3,11),C8RimCover.word 3 4 6 7 8 9 10 11),.inr ((4,6),(1,5),C8AdaptiveRow.word 0 1 5 6 4 3 2),.inr ((4,6),(0,10),C8AdaptiveRow.word 0 10 9 8 7 6 4),.inr ((4,6),(8,10),C8AdaptiveRow.word 0 11 10 8 7 6 4),.inr ((3,11),(1,5),C8AdaptiveRow.word 0 11 3 2 1 5 4),.inr ((3,11),(0,10),C8AdaptiveRow.word 2 1 0 10 11 3 4),.inl ((3,11),(8,10),C8RimCover.word 3 4 5 6 7 8 10 11),.inl ((1,5),(0,10),C8RimCover.word 0 1 5 6 7 8 9 10),.inl ((1,5),(8,10),C8RimCover.word 5 6 7 8 10 11 0 1),.inr ((0,10),(8,10),C8AdaptiveRow.word 0 10 8 7 6 5 4)]),
  ([(5,7),(9,11),(7,9),(0,4)],[.inr ((5,7),(9,11),C8AdaptiveRow.word 0 11 9 8 7 5 4),.inr ((5,7),(7,9),C8AdaptiveRow.word 0 11 10 9 7 5 4),.inl ((5,7),(0,4),C8RimCover.word 4 5 7 8 9 10 11 0),.inr ((9,11),(7,9),C8AdaptiveRow.word 0 11 9 7 6 5 4),.inl ((9,11),(0,4),C8RimCover.word 4 5 6 7 8 9 11 0),.inl ((7,9),(0,4),C8RimCover.word 4 5 6 7 9 10 11 0)]),
]⟩
private theorem check0 : C8AdaptiveRimCover.Checked p0 cover0 22 := by
  constructor <;> decide +kernel

private def p1 : List (Fin 12) := [0,2,5]
private def cover1 : C8AdaptiveRimCover.Plan 12 := ⟨[⟨2,5,(0,8),2,true,false⟩,⟨0,5,(0,10),0,false,false⟩,⟨2,5,(1,9),1,true,false⟩,⟨0,5,(1,11),1,true,true⟩,⟨0,5,(2,8),2,false,false⟩,⟨2,5,(2,10),0,false,false⟩,⟨0,5,(3,7),3,false,false⟩,⟨2,5,(3,9),1,false,false⟩,⟨2,5,(3,11),3,true,true⟩,⟨0,5,(4,6),4,false,false⟩,⟨2,5,(4,8),2,false,false⟩,⟨2,5,(4,10),4,true,true⟩,⟨0,5,(5,7),5,true,false⟩,⟨2,5,(5,9),5,true,false⟩,⟨0,5,(6,8),4,true,false⟩,⟨2,5,(6,10),4,true,false⟩,⟨0,5,(7,9),3,true,false⟩,⟨2,5,(7,11),3,true,false⟩,⟨0,5,(8,10),2,true,false⟩,⟨0,5,(9,11),1,true,false⟩],[
  ([(1,5)],[]),
  ([(3,5),(1,7),(1,10)],[.inr ((3,5),(1,7),C8AdaptiveRow.word 0 1 7 6 5 3 2),.inr ((3,5),(1,10),C8AdaptiveRow.word 0 11 10 1 2 3 5),.inr ((1,7),(1,10),C8AdaptiveRow.word 0 11 10 1 7 6 5)]),
  ([(0,4),(3,6)],[.inr ((0,4),(3,6),C8AdaptiveRow.word 2 1 0 4 3 6 5)]),
  ([(2,4),(4,7)],[.inr ((2,4),(4,7),C8AdaptiveRow.word 0 1 2 4 7 6 5)]),
  ([(0,6),(1,4),(5,8)],[.inr ((0,6),(1,4),C8AdaptiveRow.word 2 3 4 1 0 6 5),.inr ((0,6),(5,8),C8AdaptiveRow.word 2 1 0 6 7 8 5),.inl ((1,4),(5,8),C8RimCover.word 4 5 8 9 10 11 0 1)]),
  ([(2,6),(1,3)],[.inr ((2,6),(1,3),C8AdaptiveRow.word 0 1 3 4 5 6 2)]),
  ([(5,11),(0,9)],[.inr ((5,11),(0,9),C8AdaptiveRow.word 2 1 0 9 10 11 5)]),
  ([(0,3),(8,11)],[.inl ((0,3),(8,11),C8RimCover.word 3 4 5 6 7 8 11 0)]),
  ([(0,2),(6,9)],[.inr ((0,2),(6,9),C8AdaptiveRow.word 2 0 11 10 9 6 5)]),
  ([(2,5),(7,10),(2,11)],[.inl ((2,5),(7,10),C8RimCover.word 5 6 7 10 11 0 1 2),.inl ((2,5),(2,11),C8RimCover.word 5 6 7 8 9 10 11 2),.inl ((7,10),(2,11),C8RimCover.word 2 3 4 5 6 7 10 11)]),
]⟩
private theorem check1 : C8AdaptiveRimCover.Checked p1 cover1 22 := by
  constructor <;> decide +kernel

private def p2 : List (Fin 12) := [0,2,7]
private def cover2 : C8AdaptiveRimCover.Plan 12 := ⟨[⟨2,7,(0,2),0,false,false⟩,⟨2,7,(0,4),2,true,true⟩,⟨2,7,(0,10),2,true,false⟩,⟨2,7,(1,3),1,true,true⟩,⟨2,7,(1,11),1,true,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨0,7,(2,10),2,false,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨0,7,(3,9),3,false,false⟩,⟨2,7,(3,11),1,false,false⟩,⟨0,7,(4,6),4,false,true⟩,⟨0,7,(4,8),4,false,false⟩,⟨2,7,(4,10),2,false,false⟩,⟨0,7,(5,7),5,false,false⟩,⟨2,7,(5,9),3,false,false⟩,⟨2,7,(5,11),3,true,true⟩,⟨2,7,(6,8),4,false,false⟩,⟨2,7,(6,10),4,true,true⟩,⟨2,7,(7,9),5,true,false⟩,⟨2,7,(8,10),4,true,false⟩,⟨2,7,(9,11),3,true,false⟩],[
  ([(1,7)],[]),
  ([(7,11),(1,4),(1,5)],[.inr ((7,11),(1,4),C8AdaptiveRow.word 2 3 4 1 0 11 7),.inr ((7,11),(1,5),C8AdaptiveRow.word 0 11 7 6 5 1 2),.inr ((1,4),(1,5),C8AdaptiveRow.word 2 3 4 1 5 6 7)]),
  ([(3,7),(1,10),(2,5)],[.inr ((3,7),(1,10),C8AdaptiveRow.word 0 11 10 1 2 3 7),.inr ((3,7),(2,5),C8AdaptiveRow.word 0 1 2 5 4 3 7),.inl ((1,10),(2,5),C8RimCover.word 1 2 5 6 7 8 9 10)]),
  ([(0,8),(7,10)],[.inr ((0,8),(7,10),C8AdaptiveRow.word 2 1 0 8 9 10 7)]),
  ([(2,8),(5,8)],[.inr ((2,8),(5,8),C8AdaptiveRow.word 0 1 2 8 5 6 7)]),
  ([(2,6),(4,7)],[.inr ((2,6),(4,7),C8AdaptiveRow.word 0 1 2 6 5 4 7)]),
  ([(0,6),(6,9)],[.inr ((0,6),(6,9),C8AdaptiveRow.word 2 1 0 6 9 8 7)]),
  ([(0,9),(3,6),(0,3)],[.inl ((0,9),(3,6),C8RimCover.word 0 1 2 3 6 7 8 9),.inl ((0,9),(0,3),C8RimCover.word 3 4 5 6 7 8 9 0),.inl ((3,6),(0,3),C8RimCover.word 6 7 8 9 10 11 0 3)]),
  ([(8,11),(1,9),(2,11)],[.inr ((8,11),(1,9),C8AdaptiveRow.word 0 1 9 10 11 8 7),.inl ((8,11),(2,11),C8RimCover.word 2 3 4 5 6 7 8 11),.inr ((1,9),(2,11),C8AdaptiveRow.word 0 11 2 1 9 8 7)]),
]⟩
private theorem check2 : C8AdaptiveRimCover.Checked p2 cover2 22 := by
  constructor <;> decide +kernel

private def p3 : List (Fin 12) := [0,2,9]
private def cover3 : C8AdaptiveRimCover.Plan 12 := ⟨[⟨2,9,(0,4),2,false,false⟩,⟨2,9,(0,6),2,true,true⟩,⟨2,9,(1,3),1,false,false⟩,⟨2,9,(1,5),1,true,true⟩,⟨2,9,(2,4),0,false,true⟩,⟨0,9,(2,6),2,false,true⟩,⟨2,9,(3,5),1,false,true⟩,⟨0,9,(3,7),3,false,true⟩,⟨0,9,(3,11),3,false,false⟩,⟨2,9,(4,6),2,false,true⟩,⟨0,9,(4,8),4,false,true⟩,⟨0,9,(4,10),4,false,false⟩,⟨2,9,(5,7),3,false,true⟩,⟨0,9,(5,9),5,false,false⟩,⟨2,9,(5,11),3,false,false⟩,⟨2,9,(6,8),4,false,true⟩,⟨2,9,(6,10),4,false,false⟩,⟨2,9,(7,9),5,false,false⟩,⟨2,9,(7,11),3,true,true⟩,⟨2,9,(8,10),4,true,true⟩],[
  ([(1,9)],[]),
  ([(9,11),(1,4),(1,7)],[.inr ((9,11),(1,4),C8AdaptiveRow.word 2 3 4 1 0 11 9),.inr ((9,11),(1,7),C8AdaptiveRow.word 0 11 9 8 7 1 2),.inr ((1,4),(1,7),C8AdaptiveRow.word 2 3 4 1 7 8 9)]),
  ([(2,10),(7,10)],[.inr ((2,10),(7,10),C8AdaptiveRow.word 0 1 2 10 7 8 9)]),
  ([(0,10),(8,11)],[.inr ((0,10),(8,11),C8AdaptiveRow.word 2 1 0 10 11 8 9)]),
  ([(3,9),(1,10),(2,5)],[.inr ((3,9),(1,10),C8AdaptiveRow.word 0 11 10 1 2 3 9),.inr ((3,9),(2,5),C8AdaptiveRow.word 0 1 2 5 4 3 9),.inl ((1,10),(2,5),C8RimCover.word 1 2 5 6 7 8 9 10)]),
  ([(2,8),(1,11)],[.inr ((2,8),(1,11),C8AdaptiveRow.word 0 1 11 10 9 8 2)]),
  ([(0,8),(0,2),(6,9)],[.inl ((0,8),(0,2),C8RimCover.word 2 3 4 5 6 7 8 0),.inr ((0,8),(6,9),C8AdaptiveRow.word 2 1 0 8 7 6 9),.inr ((0,2),(6,9),C8AdaptiveRow.word 0 2 3 4 5 6 9)]),
  ([(5,8),(0,3),(0,9)],[.inl ((5,8),(0,3),C8RimCover.word 3 4 5 8 9 10 11 0),.inl ((5,8),(0,9),C8RimCover.word 0 1 2 3 4 5 8 9),.inl ((0,3),(0,9),C8RimCover.word 3 4 5 6 7 8 9 0)]),
  ([(3,6),(2,11)],[.inl ((3,6),(2,11),C8RimCover.word 2 3 6 7 8 9 10 11)]),
  ([(4,7)],[]),
]⟩
private theorem check3 : C8AdaptiveRimCover.Checked p3 cover3 22 := by
  constructor <;> decide +kernel

private def p4 : List (Fin 12) := [0,2,10]
private def cover4 : C8AdaptiveRimCover.Plan 12 := ⟨[⟨2,10,(1,4),2,false,false⟩,⟨2,10,(2,5),0,false,true⟩,⟨2,10,(3,6),1,false,true⟩,⟨2,10,(4,7),2,false,true⟩,⟨2,10,(5,8),3,false,true⟩,⟨2,10,(6,9),4,false,true⟩,⟨2,10,(7,10),5,false,false⟩,⟨2,10,(8,11),3,true,true⟩],[
  ([(1,10)],[]),
  ([(2,11)],[]),
  ([(0,3),(0,9)],[.inl ((0,3),(0,9),C8RimCover.word 3 4 5 6 7 8 9 0)]),
  ([(0,2),(0,8),(1,7),(5,11),(6,10),(4,8)],[.inl ((0,2),(0,8),C8RimCover.word 2 3 4 5 6 7 8 0),.inl ((0,2),(1,7),C8RimCover.word 0 1 7 6 5 4 3 2),.inr ((0,2),(5,11),C8AdaptiveRow.word 0 2 3 4 5 11 10),.inl ((0,2),(6,10),C8RimCover.word 2 3 4 5 6 10 11 0),.inl ((0,2),(4,8),C8RimCover.word 2 3 4 8 9 10 11 0),.inr ((0,8),(1,7),C8AdaptiveRow.word 2 1 7 8 0 11 10),.inr ((0,8),(5,11),C8AdaptiveRow.word 0 8 7 6 5 11 10),.inr ((0,8),(6,10),C8AdaptiveRow.word 2 1 0 8 7 6 10),.inr ((0,8),(4,8),C8AdaptiveRow.word 2 3 4 8 0 11 10),.inr ((1,7),(5,11),C8AdaptiveRow.word 0 1 7 6 5 11 10),.inr ((1,7),(6,10),C8AdaptiveRow.word 0 11 10 6 7 1 2),.inr ((1,7),(4,8),C8AdaptiveRow.word 0 1 7 8 4 3 2),.inr ((5,11),(6,10),C8AdaptiveRow.word 2 1 0 11 5 6 10),.inr ((5,11),(4,8),C8AdaptiveRow.word 0 11 5 4 8 9 10),.inr ((6,10),(4,8),C8AdaptiveRow.word 2 3 4 8 7 6 10)]),
  ([(0,10),(5,9),(1,5),(3,7),(0,6)],[.inl ((0,10),(5,9),C8RimCover.word 0 1 2 3 4 5 9 10),.inl ((0,10),(1,5),C8RimCover.word 0 1 5 6 7 8 9 10),.inl ((0,10),(3,7),C8RimCover.word 0 1 2 3 7 8 9 10),.inr ((0,10),(0,6),C8AdaptiveRow.word 2 3 4 5 6 0 10),.inr ((5,9),(1,5),C8AdaptiveRow.word 0 11 10 9 5 1 2),.inr ((5,9),(3,7),C8AdaptiveRow.word 2 3 7 6 5 9 10),.inr ((5,9),(0,6),C8AdaptiveRow.word 2 1 0 6 5 9 10),.inr ((1,5),(3,7),C8AdaptiveRow.word 0 1 5 6 7 3 2),.inr ((1,5),(0,6),C8AdaptiveRow.word 2 1 5 6 0 11 10),.inr ((3,7),(0,6),C8AdaptiveRow.word 2 3 7 6 0 11 10)]),
  ([(1,11),(7,11),(2,6),(0,4),(3,9)],[.inl ((1,11),(7,11),C8RimCover.word 1 2 3 4 5 6 7 11),.inl ((1,11),(2,6),C8RimCover.word 1 2 6 7 8 9 10 11),.inr ((1,11),(0,4),C8AdaptiveRow.word 0 4 3 2 1 11 10),.inr ((1,11),(3,9),C8AdaptiveRow.word 0 1 11 10 9 3 2),.inr ((7,11),(2,6),C8AdaptiveRow.word 0 1 2 6 7 11 10),.inr ((7,11),(0,4),C8AdaptiveRow.word 0 4 5 6 7 11 10),.inl ((7,11),(3,9),C8RimCover.word 3 4 5 6 7 11 10 9),.inr ((2,6),(0,4),C8AdaptiveRow.word 2 6 5 4 0 11 10),.inr ((2,6),(3,9),C8AdaptiveRow.word 2 6 5 4 3 9 10),.inr ((0,4),(3,9),C8AdaptiveRow.word 2 1 0 4 3 9 10)]),
  ([(1,3),(4,10),(2,8),(9,11)],[.inr ((1,3),(4,10),C8AdaptiveRow.word 0 11 10 4 3 1 2),.inl ((1,3),(2,8),C8RimCover.word 1 2 8 7 6 5 4 3),.inr ((1,3),(9,11),C8AdaptiveRow.word 2 3 1 0 11 9 10),.inr ((4,10),(2,8),C8AdaptiveRow.word 2 8 7 6 5 4 10),.inl ((4,10),(9,11),C8RimCover.word 4 5 6 7 8 9 11 10),.inr ((2,8),(9,11),C8AdaptiveRow.word 0 1 2 8 9 11 10)]),
  ([(2,10),(2,4),(4,6),(8,10),(6,8)],[.inl ((2,10),(2,4),C8RimCover.word 4 5 6 7 8 9 10 2),.inl ((2,10),(4,6),C8RimCover.word 2 3 4 6 7 8 9 10),.inl ((2,10),(8,10),C8RimCover.word 2 3 4 5 6 7 8 10),.inl ((2,10),(6,8),C8RimCover.word 2 3 4 5 6 8 9 10),.inr ((2,4),(4,6),C8AdaptiveRow.word 2 4 6 7 8 9 10),.inr ((2,4),(8,10),C8AdaptiveRow.word 2 4 5 6 7 8 10),.inr ((2,4),(6,8),C8AdaptiveRow.word 2 4 5 6 8 9 10),.inr ((4,6),(8,10),C8AdaptiveRow.word 2 3 4 6 7 8 10),.inr ((4,6),(6,8),C8AdaptiveRow.word 2 3 4 6 8 9 10),.inr ((8,10),(6,8),C8AdaptiveRow.word 2 3 4 5 6 8 10)]),
  ([(5,7),(3,11),(7,9),(1,9),(3,5)],[.inl ((5,7),(3,11),C8RimCover.word 3 4 5 7 8 9 10 11),.inr ((5,7),(7,9),C8AdaptiveRow.word 2 3 4 5 7 9 10),.inl ((5,7),(1,9),C8RimCover.word 1 2 3 4 5 7 8 9),.inr ((5,7),(3,5),C8AdaptiveRow.word 2 3 5 7 8 9 10),.inl ((3,11),(7,9),C8RimCover.word 3 4 5 6 7 9 10 11),.inr ((3,11),(1,9),C8AdaptiveRow.word 0 1 9 10 11 3 2),.inl ((3,11),(3,5),C8RimCover.word 5 6 7 8 9 10 11 3),.inl ((7,9),(1,9),C8RimCover.word 1 2 3 4 5 6 7 9),.inr ((7,9),(3,5),C8AdaptiveRow.word 2 3 5 6 7 9 10),.inl ((1,9),(3,5),C8RimCover.word 1 2 3 5 6 7 8 9)]),
]⟩
private theorem check4 : C8AdaptiveRimCover.Checked p4 cover4 22 := by
  constructor <;> decide +kernel

private def p5 : List (Fin 12) := [0,3,5]
private def cover5 : C8AdaptiveRimCover.Plan 12 := ⟨[⟨0,3,(0,8),0,false,false⟩,⟨0,5,(0,10),0,false,false⟩,⟨0,3,(1,7),1,false,false⟩,⟨0,5,(1,9),1,false,false⟩,⟨0,5,(1,11),1,true,true⟩,⟨0,3,(2,6),2,false,false⟩,⟨0,5,(2,8),2,false,false⟩,⟨0,5,(2,10),2,true,true⟩,⟨0,5,(3,7),3,false,false⟩,⟨0,5,(3,9),3,true,true⟩,⟨0,5,(4,6),4,false,false⟩,⟨0,5,(4,8),4,true,true⟩,⟨0,5,(5,7),5,true,false⟩,⟨0,3,(5,9),3,true,false⟩,⟨0,5,(6,8),4,true,false⟩,⟨0,3,(6,10),2,true,false⟩,⟨0,5,(7,9),3,true,false⟩,⟨0,3,(7,11),1,true,false⟩,⟨0,5,(8,10),2,true,false⟩,⟨0,5,(9,11),1,true,false⟩],[
  ([(0,4)],[]),
  ([(0,2),(4,10),(4,7)],[.inr ((0,2),(4,10),C8AdaptiveRow.word 3 2 0 11 10 4 5),.inr ((0,2),(4,7),C8AdaptiveRow.word 0 2 3 4 7 6 5),.inr ((4,10),(4,7),C8AdaptiveRow.word 0 11 10 4 7 6 5)]),
  ([(1,5),(2,11)],[.inr ((1,5),(2,11),C8AdaptiveRow.word 0 11 2 1 5 4 3)]),
  ([(1,3),(1,10)],[.inr ((1,3),(1,10),C8AdaptiveRow.word 0 11 10 1 3 4 5)]),
  ([(0,6),(1,4),(5,8)],[.inr ((0,6),(1,4),C8AdaptiveRow.word 0 6 5 4 1 2 3),.inr ((0,6),(5,8),C8AdaptiveRow.word 0 6 7 8 5 4 3),.inl ((1,4),(5,8),C8RimCover.word 4 5 8 9 10 11 0 1)]),
  ([(5,11),(2,4)],[.inr ((5,11),(2,4),C8AdaptiveRow.word 3 4 2 1 0 11 5)]),
  ([(3,11),(0,9),(3,5)],[.inr ((3,11),(0,9),C8AdaptiveRow.word 0 9 10 11 3 4 5),.inl ((3,11),(3,5),C8RimCover.word 5 6 7 8 9 10 11 3),.inr ((0,9),(3,5),C8AdaptiveRow.word 0 9 8 7 6 5 3)]),
  ([(7,10),(0,3),(3,6)],[.inl ((7,10),(0,3),C8RimCover.word 3 4 5 6 7 10 11 0),.inl ((7,10),(3,6),C8RimCover.word 6 7 10 11 0 1 2 3),.inl ((0,3),(3,6),C8RimCover.word 6 7 8 9 10 11 0 3)]),
  ([(8,11),(2,5)],[.inl ((8,11),(2,5),C8RimCover.word 5 6 7 8 11 0 1 2)]),
  ([(6,9)],[]),
]⟩
private theorem check5 : C8AdaptiveRimCover.Checked p5 cover5 22 := by
  constructor <;> decide +kernel

private def p8 : List (Fin 12) := [0,3,10]
private def cover8 : C8AdaptiveRimCover.Plan 12 := ⟨[⟨3,10,(0,6),3,false,false⟩,⟨3,10,(0,8),3,true,true⟩,⟨3,10,(1,5),2,false,false⟩,⟨3,10,(1,7),2,true,true⟩,⟨0,3,(1,9),3,true,true⟩,⟨3,10,(2,4),1,false,false⟩,⟨3,10,(2,6),1,true,true⟩,⟨0,3,(2,8),4,true,true⟩,⟨3,10,(3,5),0,false,true⟩,⟨0,3,(3,7),5,true,false⟩,⟨3,10,(4,6),1,false,true⟩,⟨0,3,(4,8),4,true,false⟩,⟨3,10,(5,7),2,false,true⟩,⟨0,3,(5,9),3,true,false⟩,⟨3,10,(6,8),3,false,true⟩,⟨0,3,(6,10),2,true,false⟩,⟨3,10,(7,9),4,false,true⟩,⟨3,10,(7,11),4,false,false⟩,⟨3,10,(8,10),5,false,false⟩,⟨3,10,(9,11),4,true,true⟩],[
  ([(3,11)],[]),
  ([(1,3),(5,11),(8,11)],[.inr ((1,3),(5,11),C8AdaptiveRow.word 0 1 3 4 5 11 10),.inr ((1,3),(8,11),C8AdaptiveRow.word 3 1 0 11 8 9 10),.inr ((5,11),(8,11),C8AdaptiveRow.word 3 4 5 11 8 9 10)]),
  ([(0,2),(2,5)],[.inr ((0,2),(2,5),C8AdaptiveRow.word 3 4 5 2 0 11 10)]),
  ([(2,10),(1,4)],[.inr ((2,10),(1,4),C8AdaptiveRow.word 0 11 10 2 1 4 3)]),
  ([(4,10),(3,6),(2,11)],[.inr ((4,10),(3,6),C8AdaptiveRow.word 0 11 10 4 5 6 3),.inr ((4,10),(2,11),C8AdaptiveRow.word 0 1 2 11 10 4 3),.inl ((3,6),(2,11),C8RimCover.word 2 3 6 7 8 9 10 11)]),
  ([(0,4),(0,10)],[.inl ((0,4),(0,10),C8RimCover.word 4 5 6 7 8 9 10 0)]),
  ([(1,11),(3,9)],[.inr ((1,11),(3,9),C8AdaptiveRow.word 0 11 1 2 3 9 10)]),
  ([(6,9),(0,9),(0,3)],[.inl ((6,9),(0,9),C8RimCover.word 0 1 2 3 4 5 6 9),.inl ((6,9),(0,3),C8RimCover.word 3 4 5 6 9 10 11 0),.inl ((0,9),(0,3),C8RimCover.word 3 4 5 6 7 8 9 0)]),
  ([(5,8),(1,10)],[.inl ((5,8),(1,10),C8RimCover.word 1 2 3 4 5 8 9 10)]),
  ([(4,7),(7,10)],[.inl ((4,7),(7,10),C8RimCover.word 10 11 0 1 2 3 4 7)]),
]⟩
private theorem check8 : C8AdaptiveRimCover.Checked p8 cover8 22 := by
  constructor <;> decide +kernel

private def p10 : List (Fin 12) := [0,4,8]
private def cover10 : C8AdaptiveRimCover.Plan 12 := ⟨[⟨4,8,(0,3),1,true,false⟩,⟨4,8,(0,9),4,true,false⟩,⟨4,8,(1,4),0,false,false⟩,⟨4,8,(1,10),3,true,false⟩,⟨4,8,(2,5),2,true,true⟩,⟨4,8,(2,11),2,true,false⟩,⟨0,8,(3,6),3,false,true⟩,⟨0,8,(4,7),4,false,true⟩,⟨0,8,(5,8),5,false,false⟩,⟨0,8,(6,9),3,true,true⟩,⟨4,8,(7,10),3,false,false⟩,⟨4,8,(8,11),5,true,false⟩],[
  ([(1,5),(3,7),(5,9),(7,11),(2,4),(0,6),(8,10),(0,2),(0,10),(1,9),(2,8),(4,10),(3,11),(4,6),(6,8)],[.inr ((1,5),(3,7),C8AdaptiveRow.word 0 1 5 4 3 7 8),.inr ((1,5),(5,9),C8AdaptiveRow.word 4 3 2 1 5 9 8),.inr ((1,5),(7,11),C8AdaptiveRow.word 4 5 1 0 11 7 8),.inr ((1,5),(2,4),C8AdaptiveRow.word 4 2 1 5 6 7 8),.inr ((1,5),(0,6),C8AdaptiveRow.word 0 6 5 1 2 3 4),.inl ((1,5),(8,10),C8RimCover.word 5 6 7 8 10 11 0 1),.inr ((1,5),(0,2),C8AdaptiveRow.word 0 2 1 5 6 7 8),.inl ((1,5),(0,10),C8RimCover.word 0 1 5 6 7 8 9 10),.inr ((1,5),(1,9),C8AdaptiveRow.word 0 11 10 9 1 5 4),.inr ((1,5),(2,8),C8AdaptiveRow.word 0 1 5 4 3 2 8),.inr ((1,5),(4,10),C8AdaptiveRow.word 0 1 5 4 10 9 8),.inr ((1,5),(3,11),C8AdaptiveRow.word 0 11 3 2 1 5 4),.inr ((1,5),(4,6),C8AdaptiveRow.word 0 1 5 4 6 7 8),.inl ((1,5),(6,8),C8RimCover.word 5 6 8 9 10 11 0 1),.inr ((3,7),(5,9),C8AdaptiveRow.word 4 3 7 6 5 9 8),.inr ((3,7),(7,11),C8AdaptiveRow.word 4 3 7 11 10 9 8),.inr ((3,7),(2,4),C8AdaptiveRow.word 0 1 2 4 3 7 8),.inr ((3,7),(0,6),C8AdaptiveRow.word 0 6 5 4 3 7 8),.inl ((3,7),(8,10),C8RimCover.word 7 8 10 11 0 1 2 3),.inl ((3,7),(0,2),C8RimCover.word 2 3 7 8 9 10 11 0),.inl ((3,7),(0,10),C8RimCover.word 0 1 2 3 7 8 9 10),.inr ((3,7),(1,9),C8AdaptiveRow.word 0 1 9 8 7 3 4),.inr ((3,7),(2,8),C8AdaptiveRow.word 0 1 2 8 7 3 4),.inr ((3,7),(4,10),C8AdaptiveRow.word 0 11 10 4 3 7 8),.inr ((3,7),(3,11),C8AdaptiveRow.word 0 11 3 7 6 5 4),.inr ((3,7),(4,6),C8AdaptiveRow.word 0 1 2 3 7 6 4),.inr ((3,7),(6,8),C8AdaptiveRow.word 0 1 2 3 7 6 8),.inr ((5,9),(7,11),C8AdaptiveRow.word 0 11 7 8 9 5 4),.inl ((5,9),(2,4),C8RimCover.word 4 5 9 10 11 0 1 2),.inr ((5,9),(0,6),C8AdaptiveRow.word 0 6 7 8 9 5 4),.inr ((5,9),(8,10),C8AdaptiveRow.word 0 11 10 8 9 5 4),.inl ((5,9),(0,2),C8RimCover.word 2 3 4 5 9 10 11 0),.inl ((5,9),(0,10),C8RimCover.word 0 1 2 3 4 5 9 10),.inr ((5,9),(1,9),C8AdaptiveRow.word 0 1 9 5 6 7 8),.inr ((5,9),(2,8),C8AdaptiveRow.word 0 1 2 8 9 5 4),.inr ((5,9),(4,10),C8AdaptiveRow.word 0 11 10 4 5 9 8),.inr ((5,9),(3,11),C8AdaptiveRow.word 0 11 3 4 5 9 8),.inr ((5,9),(4,6),C8AdaptiveRow.word 0 11 10 9 5 6 4),.inr ((5,9),(6,8),C8AdaptiveRow.word 0 11 10 9 5 6 8),.inl ((7,11),(2,4),C8RimCover.word 4 5 6 7 11 0 1 2),.inr ((7,11),(0,6),C8AdaptiveRow.word 0 6 7 11 10 9 8),.inr ((7,11),(8,10),C8AdaptiveRow.word 4 5 6 7 11 10 8),.inl ((7,11),(0,2),C8RimCover.word 2 3 4 5 6 7 11 0),.inr ((7,11),(0,10),C8AdaptiveRow.word 0 10 11 7 6 5 4),.inr ((7,11),(1,9),C8AdaptiveRow.word 0 1 9 10 11 7 8),.inr ((7,11),(2,8),C8AdaptiveRow.word 0 11 7 8 2 3 4),.inr ((7,11),(4,10),C8AdaptiveRow.word 0 11 7 8 9 10 4),.inr ((7,11),(3,11),C8AdaptiveRow.word 0 1 2 3 11 7 8),.inl ((7,11),(4,6),C8RimCover.word 6 7 11 0 1 2 3 4),.inr ((7,11),(6,8),C8AdaptiveRow.word 0 11 7 8 6 5 4),.inr ((2,4),(0,6),C8AdaptiveRow.word 4 2 1 0 6 7 8),.inr ((2,4),(8,10),C8AdaptiveRow.word 4 2 1 0 11 10 8),.inr ((2,4),(0,2),C8AdaptiveRow.word 0 2 4 5 6 7 8),.inr ((2,4),(0,10),C8AdaptiveRow.word 4 2 1 0 10 9 8),.inl ((2,4),(1,9),C8RimCover.word 1 2 4 5 6 7 8 9),.inr ((2,4),(2,8),C8AdaptiveRow.word 0 11 10 9 8 2 4),.inr ((2,4),(4,10),C8AdaptiveRow.word 0 1 2 4 10 9 8),.inr ((2,4),(3,11),C8AdaptiveRow.word 4 2 3 11 10 9 8),.inr ((2,4),(4,6),C8AdaptiveRow.word 0 1 2 4 6 7 8),.inr ((2,4),(6,8),C8AdaptiveRow.word 0 1 2 4 5 6 8),.inr ((0,6),(8,10),C8AdaptiveRow.word 4 5 6 0 11 10 8),.inr ((0,6),(0,2),C8AdaptiveRow.word 4 3 2 0 6 7 8),.inr ((0,6),(0,10),C8AdaptiveRow.word 4 5 6 0 10 9 8),.inr ((0,6),(1,9),C8AdaptiveRow.word 4 5 6 0 1 9 8),.inr ((0,6),(2,8),C8AdaptiveRow.word 0 6 5 4 3 2 8),.inr ((0,6),(4,10),C8AdaptiveRow.word 0 6 5 4 10 9 8),.inr ((0,6),(3,11),C8AdaptiveRow.word 4 3 11 0 6 7 8),.inr ((0,6),(4,6),C8AdaptiveRow.word 4 6 0 11 10 9 8),.inr ((0,6),(6,8),C8AdaptiveRow.word 4 3 2 1 0 6 8),.inr ((8,10),(0,2),C8AdaptiveRow.word 4 3 2 0 11 10 8),.inr ((8,10),(0,10),C8AdaptiveRow.word 0 10 8 7 6 5 4),.inr ((8,10),(1,9),C8AdaptiveRow.word 4 3 2 1 9 10 8),.inr ((8,10),(2,8),C8AdaptiveRow.word 0 11 10 8 2 3 4),.inr ((8,10),(4,10),C8AdaptiveRow.word 0 1 2 3 4 10 8),.inl ((8,10),(3,11),C8RimCover.word 3 4 5 6 7 8 10 11),.inr ((8,10),(4,6),C8AdaptiveRow.word 0 11 10 8 7 6 4),.inr ((8,10),(6,8),C8AdaptiveRow.word 0 11 10 8 6 5 4),.inr ((0,2),(0,10),C8AdaptiveRow.word 4 3 2 0 10 9 8),.inr ((0,2),(1,9),C8AdaptiveRow.word 4 3 2 0 1 9 8),.inr ((0,2),(2,8),C8AdaptiveRow.word 0 2 8 7 6 5 4),.inr ((0,2),(4,10),C8AdaptiveRow.word 0 2 3 4 10 9 8),.inr ((0,2),(3,11),C8AdaptiveRow.word 0 2 3 11 10 9 8),.inr ((0,2),(4,6),C8AdaptiveRow.word 0 2 3 4 6 7 8),.inr ((0,2),(6,8),C8AdaptiveRow.word 0 2 3 4 5 6 8),.inr ((0,10),(1,9),C8AdaptiveRow.word 0 10 9 1 2 3 4),.inr ((0,10),(2,8),C8AdaptiveRow.word 0 10 9 8 2 3 4),.inr ((0,10),(4,10),C8AdaptiveRow.word 0 10 4 5 6 7 8),.inr ((0,10),(3,11),C8AdaptiveRow.word 4 3 11 0 10 9 8),.inr ((0,10),(4,6),C8AdaptiveRow.word 0 10 9 8 7 6 4),.inr ((0,10),(6,8),C8AdaptiveRow.word 0 10 9 8 6 5 4),.inr ((1,9),(2,8),C8AdaptiveRow.word 0 1 9 8 2 3 4),.inr ((1,9),(4,10),C8AdaptiveRow.word 4 10 11 0 1 9 8),.inr ((1,9),(3,11),C8AdaptiveRow.word 0 1 9 10 11 3 4),.inl ((1,9),(4,6),C8RimCover.word 1 2 3 4 6 7 8 9),.inl ((1,9),(6,8),C8RimCover.word 1 2 3 4 5 6 8 9),.inr ((2,8),(4,10),C8AdaptiveRow.word 0 1 2 8 9 10 4),.inr ((2,8),(3,11),C8AdaptiveRow.word 4 3 11 0 1 2 8),.inr ((2,8),(4,6),C8AdaptiveRow.word 0 1 2 8 7 6 4),.inr ((2,8),(6,8),C8AdaptiveRow.word 0 1 2 8 6 5 4),.inr ((4,10),(3,11),C8AdaptiveRow.word 0 1 2 3 11 10 4),.inr ((4,10),(4,6),C8AdaptiveRow.word 0 11 10 4 6 7 8),.inr ((4,10),(6,8),C8AdaptiveRow.word 0 11 10 4 5 6 8),.inl ((3,11),(4,6),C8RimCover.word 3 4 6 7 8 9 10 11),.inl ((3,11),(6,8),C8RimCover.word 3 4 5 6 8 9 10 11),.inr ((4,6),(6,8),C8AdaptiveRow.word 0 1 2 3 4 6 8)]),
  ([(2,6),(2,10),(6,10),(3,5),(1,11),(1,7),(5,11),(7,9),(3,9),(0,8)],[.inr ((2,6),(2,10),C8AdaptiveRow.word 0 11 10 2 6 5 4),.inr ((2,6),(6,10),C8AdaptiveRow.word 0 1 2 6 10 9 8),.inr ((2,6),(3,5),C8AdaptiveRow.word 0 1 2 6 5 3 4),.inl ((2,6),(1,11),C8RimCover.word 1 2 6 7 8 9 10 11),.inr ((2,6),(1,7),C8AdaptiveRow.word 0 1 7 6 2 3 4),.inr ((2,6),(5,11),C8AdaptiveRow.word 0 11 5 6 2 3 4),.inl ((2,6),(7,9),C8RimCover.word 6 7 9 10 11 0 1 2),.inr ((2,6),(3,9),C8AdaptiveRow.word 4 5 6 2 3 9 8),.inr ((2,6),(0,8),C8AdaptiveRow.word 0 8 7 6 2 3 4),.inr ((2,10),(6,10),C8AdaptiveRow.word 0 1 2 10 6 5 4),.inl ((2,10),(3,5),C8RimCover.word 2 3 5 6 7 8 9 10),.inr ((2,10),(1,11),C8AdaptiveRow.word 0 1 11 10 2 3 4),.inr ((2,10),(1,7),C8AdaptiveRow.word 0 11 10 2 1 7 8),.inr ((2,10),(5,11),C8AdaptiveRow.word 0 1 2 10 11 5 4),.inl ((2,10),(7,9),C8RimCover.word 2 3 4 5 6 7 9 10),.inr ((2,10),(3,9),C8AdaptiveRow.word 0 1 2 10 9 3 4),.inr ((2,10),(0,8),C8AdaptiveRow.word 0 8 9 10 2 3 4),.inl ((6,10),(3,5),C8RimCover.word 5 6 10 11 0 1 2 3),.inl ((6,10),(1,11),C8RimCover.word 1 2 3 4 5 6 10 11),.inr ((6,10),(1,7),C8AdaptiveRow.word 0 1 7 6 10 9 8),.inr ((6,10),(5,11),C8AdaptiveRow.word 0 11 5 6 10 9 8),.inr ((6,10),(7,9),C8AdaptiveRow.word 0 11 10 6 7 9 8),.inr ((6,10),(3,9),C8AdaptiveRow.word 4 3 9 10 6 7 8),.inr ((6,10),(0,8),C8AdaptiveRow.word 0 8 9 10 6 5 4),.inr ((3,5),(1,11),C8AdaptiveRow.word 0 11 1 2 3 5 4),.inr ((3,5),(1,7),C8AdaptiveRow.word 0 1 7 6 5 3 4),.inr ((3,5),(5,11),C8AdaptiveRow.word 4 3 5 11 10 9 8),.inr ((3,5),(7,9),C8AdaptiveRow.word 4 3 5 6 7 9 8),.inr ((3,5),(3,9),C8AdaptiveRow.word 0 11 10 9 3 5 4),.inl ((3,5),(0,8),C8RimCover.word 0 1 2 3 5 6 7 8),.inr ((1,11),(1,7),C8AdaptiveRow.word 0 11 1 7 6 5 4),.inr ((1,11),(5,11),C8AdaptiveRow.word 0 1 11 5 6 7 8),.inr ((1,11),(7,9),C8AdaptiveRow.word 0 1 11 10 9 7 8),.inr ((1,11),(3,9),C8AdaptiveRow.word 0 1 11 10 9 3 4),.inr ((1,11),(0,8),C8AdaptiveRow.word 4 3 2 1 11 0 8),.inr ((1,7),(5,11),C8AdaptiveRow.word 4 5 11 0 1 7 8),.inr ((1,7),(7,9),C8AdaptiveRow.word 4 3 2 1 7 9 8),.inr ((1,7),(3,9),C8AdaptiveRow.word 0 1 7 8 9 3 4),.inr ((1,7),(0,8),C8AdaptiveRow.word 0 8 7 1 2 3 4),.inr ((5,11),(7,9),C8AdaptiveRow.word 0 11 5 6 7 9 8),.inr ((5,11),(3,9),C8AdaptiveRow.word 0 11 5 4 3 9 8),.inr ((5,11),(0,8),C8AdaptiveRow.word 0 8 9 10 11 5 4),.inr ((7,9),(3,9),C8AdaptiveRow.word 0 1 2 3 9 7 8),.inr ((7,9),(0,8),C8AdaptiveRow.word 0 8 9 7 6 5 4),.inr ((3,9),(0,8),C8AdaptiveRow.word 4 3 9 10 11 0 8)]),
  ([(9,11),(1,3),(4,8)],[.inr ((9,11),(1,3),C8AdaptiveRow.word 4 3 1 0 11 9 8),.inl ((9,11),(4,8),C8RimCover.word 8 9 11 0 1 2 3 4),.inl ((1,3),(4,8),C8RimCover.word 3 4 8 9 10 11 0 1)]),
  ([(5,7),(0,4)],[.inl ((5,7),(0,4),C8RimCover.word 4 5 7 8 9 10 11 0)]),
]⟩
private theorem check10 : C8AdaptiveRimCover.Checked p10 cover10 22 := by
  constructor <;> decide +kernel

private def p12 : List (Fin 12) := [0,5,7]
private def cover12 : C8AdaptiveRimCover.Plan 12 := ⟨[⟨0,7,(0,2),0,false,true⟩,⟨0,5,(0,10),0,false,false⟩,⟨0,7,(1,3),1,false,true⟩,⟨0,5,(1,9),1,false,false⟩,⟨0,7,(1,11),1,false,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨0,5,(2,8),2,false,false⟩,⟨0,7,(2,10),2,false,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨0,5,(3,7),3,false,false⟩,⟨0,7,(3,9),3,false,false⟩,⟨0,7,(3,11),1,true,true⟩,⟨0,7,(4,6),4,false,true⟩,⟨0,7,(4,8),4,false,false⟩,⟨0,7,(4,10),2,true,true⟩,⟨0,7,(5,7),5,false,false⟩,⟨0,7,(5,9),3,true,true⟩,⟨0,7,(6,8),4,true,true⟩,⟨0,5,(7,9),3,true,false⟩,⟨0,5,(8,10),2,true,false⟩,⟨0,5,(9,11),1,true,false⟩],[
  ([(0,6)],[]),
  ([(0,8),(3,6),(2,6)],[.inr ((0,8),(3,6),C8AdaptiveRow.word 0 8 7 6 3 4 5),.inr ((0,8),(2,6),C8AdaptiveRow.word 5 6 2 1 0 8 7),.inr ((3,6),(2,6),C8AdaptiveRow.word 0 1 2 6 3 4 5)]),
  ([(0,4),(6,9),(2,5)],[.inr ((0,4),(6,9),C8AdaptiveRow.word 0 4 5 6 9 8 7),.inr ((0,4),(2,5),C8AdaptiveRow.word 0 4 3 2 5 6 7),.inl ((6,9),(2,5),C8RimCover.word 5 6 9 10 11 0 1 2)]),
  ([(7,11),(1,10)],[.inr ((7,11),(1,10),C8AdaptiveRow.word 0 1 10 11 7 6 5)]),
  ([(5,11),(0,9)],[.inr ((5,11),(0,9),C8AdaptiveRow.word 0 9 10 11 5 6 7)]),
  ([(1,5),(2,11),(6,10)],[.inr ((1,5),(2,11),C8AdaptiveRow.word 0 11 2 1 5 6 7),.inr ((1,5),(6,10),C8AdaptiveRow.word 5 1 0 11 10 6 7),.inr ((2,11),(6,10),C8AdaptiveRow.word 0 1 2 11 10 6 5)]),
  ([(1,7),(0,3)],[.inr ((1,7),(0,3),C8AdaptiveRow.word 0 3 2 1 7 6 5)]),
  ([(7,10),(4,7),(1,4)],[.inl ((7,10),(4,7),C8RimCover.word 10 11 0 1 2 3 4 7),.inl ((7,10),(1,4),C8RimCover.word 4 5 6 7 10 11 0 1),.inl ((4,7),(1,4),C8RimCover.word 7 8 9 10 11 0 1 4)]),
  ([(5,8),(8,11)],[.inl ((5,8),(8,11),C8RimCover.word 11 0 1 2 3 4 5 8)]),
]⟩
private theorem check12 : C8AdaptiveRimCover.Checked p12 cover12 22 := by
  constructor <;> decide +kernel

private def p15 : List (Fin 12) := [0,5,10]
private def cover15 : C8AdaptiveRimCover.Plan 12 := ⟨[⟨5,10,(0,2),3,true,false⟩,⟨5,10,(0,8),3,false,false⟩,⟨5,10,(0,10),5,true,false⟩,⟨5,10,(1,3),2,true,false⟩,⟨5,10,(1,7),2,false,false⟩,⟨5,10,(1,9),4,true,true⟩,⟨5,10,(1,11),4,true,false⟩,⟨5,10,(2,4),1,true,false⟩,⟨5,10,(2,6),1,false,false⟩,⟨5,10,(2,8),3,true,true⟩,⟨0,5,(2,10),2,true,true⟩,⟨5,10,(3,5),0,false,false⟩,⟨5,10,(3,7),2,true,true⟩,⟨0,5,(3,9),3,true,true⟩,⟨5,10,(4,6),1,true,true⟩,⟨0,5,(4,8),4,true,true⟩,⟨0,5,(5,7),5,true,false⟩,⟨0,5,(6,8),4,true,false⟩,⟨0,5,(7,9),3,true,false⟩,⟨0,5,(8,10),2,true,false⟩,⟨5,10,(9,11),4,false,false⟩],[
  ([(2,11),(8,11),(3,6),(7,11),(4,10)],[.inl ((2,11),(8,11),C8RimCover.word 2 3 4 5 6 7 8 11),.inl ((2,11),(3,6),C8RimCover.word 2 3 6 7 8 9 10 11),.inr ((2,11),(7,11),C8AdaptiveRow.word 0 1 2 11 7 6 5),.inr ((2,11),(4,10),C8AdaptiveRow.word 0 1 2 11 10 4 5),.inl ((8,11),(3,6),C8RimCover.word 6 7 8 11 0 1 2 3),.inr ((8,11),(7,11),C8AdaptiveRow.word 5 6 7 11 8 9 10),.inr ((8,11),(4,10),C8AdaptiveRow.word 0 11 8 9 10 4 5),.inr ((3,6),(7,11),C8AdaptiveRow.word 0 11 7 6 3 4 5),.inr ((3,6),(4,10),C8AdaptiveRow.word 0 11 10 4 3 6 5),.inr ((7,11),(4,10),C8AdaptiveRow.word 0 11 7 6 5 4 10)]),
  ([(4,7),(3,11),(1,4),(1,10)],[.inr ((4,7),(3,11),C8AdaptiveRow.word 0 11 3 4 7 6 5),.inl ((4,7),(1,4),C8RimCover.word 7 8 9 10 11 0 1 4),.inl ((4,7),(1,10),C8RimCover.word 1 2 3 4 7 8 9 10),.inr ((3,11),(1,4),C8AdaptiveRow.word 0 11 3 2 1 4 5),.inr ((3,11),(1,10),C8AdaptiveRow.word 0 1 10 11 3 4 5),.inl ((1,4),(1,10),C8RimCover.word 4 5 6 7 8 9 10 1)]),
  ([(0,3),(0,9),(6,9)],[.inl ((0,3),(0,9),C8RimCover.word 3 4 5 6 7 8 9 0),.inl ((0,3),(6,9),C8RimCover.word 3 4 5 6 9 10 11 0),.inl ((0,9),(6,9),C8RimCover.word 0 1 2 3 4 5 6 9)]),
  ([(5,8),(0,6)],[.inr ((5,8),(0,6),C8AdaptiveRow.word 5 8 7 6 0 11 10)]),
  ([(7,10),(5,9)],[.inr ((7,10),(5,9),C8AdaptiveRow.word 0 11 10 7 8 9 5)]),
  ([(0,4),(2,5)],[.inr ((0,4),(2,5),C8AdaptiveRow.word 5 2 3 4 0 11 10)]),
  ([(5,11)],[]),
  ([(6,10)],[]),
  ([(1,5)],[]),
]⟩
private theorem check15 : C8AdaptiveRimCover.Checked p15 cover15 22 := by
  constructor <;> decide +kernel

private def p16 : List (Fin 12) := [0,7,9]
private def cover16 : C8AdaptiveRimCover.Plan 12 := ⟨[⟨0,7,(0,2),0,false,true⟩,⟨0,9,(0,4),0,false,true⟩,⟨0,7,(1,3),1,false,true⟩,⟨0,9,(1,5),1,false,true⟩,⟨0,7,(1,11),1,false,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨0,9,(2,6),2,false,true⟩,⟨0,7,(2,10),2,false,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨0,9,(3,7),3,false,true⟩,⟨0,7,(3,9),3,false,false⟩,⟨0,9,(3,11),3,false,false⟩,⟨0,7,(4,6),4,false,true⟩,⟨0,9,(4,8),4,false,true⟩,⟨0,9,(4,10),4,false,false⟩,⟨0,7,(5,7),5,false,false⟩,⟨0,9,(5,9),5,false,false⟩,⟨0,9,(5,11),1,true,true⟩,⟨0,7,(6,8),4,true,true⟩,⟨0,9,(6,10),2,true,true⟩],[
  ([(0,8)],[]),
  ([(0,10),(2,8),(5,8)],[.inr ((0,10),(2,8),C8AdaptiveRow.word 7 8 2 1 0 10 9),.inr ((0,10),(5,8),C8AdaptiveRow.word 0 10 9 8 5 6 7),.inr ((2,8),(5,8),C8AdaptiveRow.word 0 1 2 8 5 6 7)]),
  ([(9,11),(2,11)],[.inr ((9,11),(2,11),C8AdaptiveRow.word 0 1 2 11 9 8 7)]),
  ([(7,11),(1,10)],[.inr ((7,11),(1,10),C8AdaptiveRow.word 0 1 10 11 7 8 9)]),
  ([(1,7),(0,3),(8,11)],[.inr ((1,7),(0,3),C8AdaptiveRow.word 0 3 2 1 7 8 9),.inr ((1,7),(8,11),C8AdaptiveRow.word 0 1 7 8 11 10 9),.inl ((0,3),(8,11),C8RimCover.word 3 4 5 6 7 8 11 0)]),
  ([(0,6),(8,10)],[.inr ((0,6),(8,10),C8AdaptiveRow.word 7 6 0 11 10 8 9)]),
  ([(1,9),(7,9)],[.inl ((1,9),(7,9),C8RimCover.word 1 2 3 4 5 6 7 9)]),
  ([(2,5),(6,9),(0,9)],[.inl ((2,5),(6,9),C8RimCover.word 5 6 9 10 11 0 1 2),.inl ((2,5),(0,9),C8RimCover.word 0 1 2 5 6 7 8 9),.inl ((6,9),(0,9),C8RimCover.word 0 1 2 3 4 5 6 9)]),
  ([(3,6),(7,10)],[.inl ((3,6),(7,10),C8RimCover.word 6 7 10 11 0 1 2 3)]),
  ([(4,7),(1,4)],[.inl ((4,7),(1,4),C8RimCover.word 7 8 9 10 11 0 1 4)]),
]⟩
private theorem check16 : C8AdaptiveRimCover.Checked p16 cover16 22 := by
  constructor <;> decide +kernel

private def p17 : List (Fin 12) := [0,7,10]
private def cover17 : C8AdaptiveRimCover.Plan 12 := ⟨[⟨0,7,(0,2),0,false,true⟩,⟨7,10,(0,4),3,true,false⟩,⟨0,7,(1,3),1,false,true⟩,⟨7,10,(1,5),2,true,false⟩,⟨7,10,(1,9),2,false,false⟩,⟨0,7,(1,11),1,false,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨7,10,(2,6),1,true,false⟩,⟨7,10,(2,8),1,false,false⟩,⟨7,10,(2,10),5,true,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨7,10,(3,7),0,false,false⟩,⟨7,10,(3,9),4,true,true⟩,⟨7,10,(3,11),4,true,false⟩,⟨0,7,(4,6),4,false,true⟩,⟨7,10,(4,8),3,true,true⟩,⟨0,7,(4,10),2,true,true⟩,⟨0,7,(5,7),5,false,false⟩,⟨0,7,(5,9),3,true,true⟩,⟨0,7,(6,8),4,true,true⟩],[
  ([(7,11)],[]),
  ([(7,9),(5,11),(2,11)],[.inr ((7,9),(5,11),C8AdaptiveRow.word 0 11 5 6 7 9 10),.inr ((7,9),(2,11),C8AdaptiveRow.word 0 1 2 11 10 9 7),.inr ((5,11),(2,11),C8AdaptiveRow.word 0 1 2 11 5 6 7)]),
  ([(0,8),(5,8)],[.inr ((0,8),(5,8),C8AdaptiveRow.word 7 6 5 8 0 11 10)]),
  ([(8,10),(6,9)],[.inr ((8,10),(6,9),C8AdaptiveRow.word 0 11 10 8 9 6 7)]),
  ([(0,6),(8,11),(4,7)],[.inr ((0,6),(8,11),C8AdaptiveRow.word 7 6 0 11 8 9 10),.inr ((0,6),(4,7),C8AdaptiveRow.word 7 4 5 6 0 11 10),.inl ((8,11),(4,7),C8RimCover.word 7 8 11 0 1 2 3 4)]),
  ([(6,10),(0,10)],[.inl ((6,10),(0,10),C8RimCover.word 0 1 2 3 4 5 6 10)]),
  ([(1,7),(9,11)],[.inr ((1,7),(9,11),C8AdaptiveRow.word 0 1 7 8 9 11 10)]),
  ([(0,3),(3,6),(7,10)],[.inl ((0,3),(3,6),C8RimCover.word 6 7 8 9 10 11 0 3),.inl ((0,3),(7,10),C8RimCover.word 3 4 5 6 7 10 11 0),.inl ((3,6),(7,10),C8RimCover.word 6 7 10 11 0 1 2 3)]),
  ([(2,5),(1,10)],[.inl ((2,5),(1,10),C8RimCover.word 1 2 5 6 7 8 9 10)]),
  ([(1,4),(0,9)],[.inl ((1,4),(0,9),C8RimCover.word 0 1 4 5 6 7 8 9)]),
]⟩
private theorem check17 : C8AdaptiveRimCover.Checked p17 cover17 22 := by
  constructor <;> decide +kernel

private def p18 : List (Fin 12) := [0,8,10]
private def cover18 : C8AdaptiveRimCover.Plan 12 := ⟨[⟨0,8,(0,3),0,false,true⟩,⟨0,8,(1,4),1,false,true⟩,⟨0,8,(2,5),2,false,true⟩,⟨0,8,(2,11),2,false,false⟩,⟨0,8,(3,6),3,false,true⟩,⟨0,8,(4,7),4,false,true⟩,⟨0,8,(5,8),5,false,false⟩,⟨0,8,(6,9),3,true,true⟩],[
  ([(0,9)],[]),
  ([(8,11)],[]),
  ([(7,10),(1,10)],[.inl ((7,10),(1,10),C8RimCover.word 1 2 3 4 5 6 7 10)]),
  ([(8,10),(2,10),(5,11),(3,9),(2,6),(4,8)],[.inl ((8,10),(2,10),C8RimCover.word 2 3 4 5 6 7 8 10),.inr ((8,10),(5,11),C8AdaptiveRow.word 0 11 5 6 7 8 10),.inl ((8,10),(3,9),C8RimCover.word 3 4 5 6 7 8 10 9),.inl ((8,10),(2,6),C8RimCover.word 6 7 8 10 11 0 1 2),.inl ((8,10),(4,8),C8RimCover.word 10 11 0 1 2 3 4 8),.inr ((2,10),(5,11),C8AdaptiveRow.word 0 11 5 4 3 2 10),.inr ((2,10),(3,9),C8AdaptiveRow.word 0 11 10 2 3 9 8),.inr ((2,10),(2,6),C8AdaptiveRow.word 0 11 10 2 6 7 8),.inr ((2,10),(4,8),C8AdaptiveRow.word 0 11 10 2 3 4 8),.inr ((5,11),(3,9),C8AdaptiveRow.word 0 11 5 4 3 9 8),.inr ((5,11),(2,6),C8AdaptiveRow.word 0 1 2 6 5 11 10),.inr ((5,11),(4,8),C8AdaptiveRow.word 0 11 5 4 8 9 10),.inr ((3,9),(2,6),C8AdaptiveRow.word 8 7 6 2 3 9 10),.inr ((3,9),(4,8),C8AdaptiveRow.word 0 11 10 9 3 4 8),.inr ((2,6),(4,8),C8AdaptiveRow.word 0 1 2 6 5 4 8)]),
  ([(0,10),(3,7),(5,9),(1,5),(6,10)],[.inl ((0,10),(3,7),C8RimCover.word 0 1 2 3 7 8 9 10),.inl ((0,10),(5,9),C8RimCover.word 0 1 2 3 4 5 9 10),.inl ((0,10),(1,5),C8RimCover.word 0 1 5 6 7 8 9 10),.inl ((0,10),(6,10),C8RimCover.word 0 1 2 3 4 5 6 10),.inr ((3,7),(5,9),C8AdaptiveRow.word 8 7 3 4 5 9 10),.inr ((3,7),(1,5),C8AdaptiveRow.word 0 1 5 4 3 7 8),.inl ((3,7),(6,10),C8RimCover.word 3 4 5 6 10 9 8 7),.inr ((5,9),(1,5),C8AdaptiveRow.word 8 9 5 1 0 11 10),.inr ((5,9),(6,10),C8AdaptiveRow.word 0 11 10 6 5 9 8),.inr ((1,5),(6,10),C8AdaptiveRow.word 0 1 5 6 10 9 8)]),
  ([(9,11),(3,11),(4,10),(2,8),(0,6)],[.inl ((9,11),(3,11),C8RimCover.word 3 4 5 6 7 8 9 11),.inl ((9,11),(4,10),C8RimCover.word 4 5 6 7 8 9 11 10),.inr ((9,11),(2,8),C8AdaptiveRow.word 0 1 2 8 9 11 10),.inr ((9,11),(0,6),C8AdaptiveRow.word 0 6 7 8 9 11 10),.inr ((3,11),(4,10),C8AdaptiveRow.word 0 11 3 4 10 9 8),.inr ((3,11),(2,8),C8AdaptiveRow.word 0 11 3 2 8 9 10),.inr ((3,11),(0,6),C8AdaptiveRow.word 0 6 5 4 3 11 10),.inr ((4,10),(2,8),C8AdaptiveRow.word 0 11 10 4 3 2 8),.inr ((4,10),(0,6),C8AdaptiveRow.word 0 6 5 4 10 9 8),.inr ((2,8),(0,6),C8AdaptiveRow.word 0 6 5 4 3 2 8)]),
  ([(7,9),(1,7),(0,4),(1,9),(6,8)],[.inr ((7,9),(1,7),C8AdaptiveRow.word 8 9 7 1 0 11 10),.inl ((7,9),(0,4),C8RimCover.word 4 5 6 7 9 10 11 0),.inl ((7,9),(1,9),C8RimCover.word 1 2 3 4 5 6 7 9),.inr ((7,9),(6,8),C8AdaptiveRow.word 0 11 10 9 7 6 8),.inr ((1,7),(0,4),C8AdaptiveRow.word 0 4 3 2 1 7 8),.inr ((1,7),(1,9),C8AdaptiveRow.word 0 11 10 9 1 7 8),.inl ((1,7),(6,8),C8RimCover.word 1 2 3 4 5 6 8 7),.inl ((0,4),(1,9),C8RimCover.word 0 1 9 8 7 6 5 4),.inl ((0,4),(6,8),C8RimCover.word 4 5 6 8 9 10 11 0),.inl ((1,9),(6,8),C8RimCover.word 1 2 3 4 5 6 8 9)]),
  ([(1,11),(0,2),(7,11)],[.inr ((1,11),(0,2),C8AdaptiveRow.word 0 2 1 11 10 9 8),.inl ((1,11),(7,11),C8RimCover.word 1 2 3 4 5 6 7 11),.inl ((0,2),(7,11),C8RimCover.word 2 3 4 5 6 7 11 0)]),
  ([(2,4),(0,8),(4,6)],[.inl ((2,4),(0,8),C8RimCover.word 0 1 2 4 5 6 7 8),.inr ((2,4),(4,6),C8AdaptiveRow.word 0 1 2 4 6 7 8),.inl ((0,8),(4,6),C8RimCover.word 0 1 2 3 4 6 7 8)]),
  ([(1,3),(5,7),(3,5)],[.inr ((1,3),(5,7),C8AdaptiveRow.word 0 1 3 4 5 7 8),.inr ((1,3),(3,5),C8AdaptiveRow.word 0 1 3 5 6 7 8),.inr ((5,7),(3,5),C8AdaptiveRow.word 0 1 2 3 5 7 8)]),
]⟩
private theorem check18 : C8AdaptiveRimCover.Checked p18 cover18 22 := by
  constructor <;> decide +kernel

private def cells : List (Cell sharedRows12 22) := [
  .unique ⟨p0,cover0,check0⟩,
  .unique ⟨p1,cover1,check1⟩,
  .unique ⟨p2,cover2,check2⟩,
  .unique ⟨p3,cover3,check3⟩,
  .unique ⟨p4,cover4,check4⟩,
  .unique ⟨p5,cover5,check5⟩,
  .shared ⟨[0,3,7],[⟨0,7,(0,2),0,false,true⟩,⟨0,7,(1,3),1,false,true⟩,⟨0,3,(1,7),1,false,false⟩,⟨0,7,(6,8),4,true,true⟩,⟨0,7,(3,11),1,true,true⟩,⟨0,7,(3,5),3,false,true⟩,⟨0,7,(4,10),2,true,true⟩,⟨0,3,(0,8),0,false,false⟩,⟨0,7,(3,9),3,false,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨0,3,(7,11),1,true,false⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,3,8],[⟨3,8,(0,2),1,true,false⟩,⟨3,8,(1,3),0,false,false⟩,⟨3,8,(8,10),5,true,false⟩,⟨3,8,(0,10),3,true,false⟩,⟨3,8,(5,11),2,false,false⟩,⟨0,3,(3,7),5,true,false⟩,⟨3,8,(1,11),2,true,false⟩,⟨3,8,(0,6),3,true,true⟩,⟨0,3,(4,8),4,true,false⟩],by constructor <;> decide +kernel⟩,
  .unique ⟨p8,cover8,check8⟩,
  .shared ⟨[0,4,7],[⟨0,7,(0,2),0,false,true⟩,⟨0,7,(1,3),1,false,true⟩,⟨0,7,(1,11),1,false,false⟩,⟨4,7,(0,6),4,true,true⟩,⟨0,7,(4,8),4,false,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨0,7,(4,10),2,true,true⟩,⟨4,7,(0,8),4,true,false⟩,⟨0,7,(3,9),3,false,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨4,7,(7,11),5,true,false⟩],by constructor <;> decide +kernel⟩,
  .unique ⟨p10,cover10,check10⟩,
  .shared ⟨[0,4,9],[⟨4,9,(0,2),2,true,false⟩,⟨4,9,(1,3),1,true,false⟩,⟨4,9,(8,10),4,false,false⟩,⟨4,9,(0,10),4,true,false⟩,⟨0,9,(5,11),1,true,true⟩,⟨0,9,(3,7),3,false,true⟩,⟨4,9,(1,11),3,true,false⟩,⟨4,9,(0,6),2,false,false⟩,⟨0,9,(4,8),4,false,true⟩],by constructor <;> decide +kernel⟩,
  .unique ⟨p12,cover12,check12⟩,
  .shared ⟨[0,5,8],[⟨0,5,(8,10),2,true,false⟩,⟨5,8,(1,7),4,true,true⟩,⟨0,5,(6,8),4,true,false⟩,⟨5,8,(3,11),2,true,false⟩,⟨0,5,(1,11),1,true,true⟩,⟨5,8,(0,6),1,false,false⟩,⟨0,5,(4,8),4,true,true⟩,⟨0,5,(2,8),2,false,false⟩,⟨0,5,(7,9),3,true,false⟩,⟨5,8,(0,4),1,true,false⟩,⟨0,5,(5,7),5,true,false⟩,⟨5,8,(1,5),0,false,false⟩,⟨5,8,(2,10),3,true,false⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,5,9],[⟨0,5,(8,10),2,true,false⟩,⟨0,5,(0,10),0,false,false⟩,⟨0,9,(5,11),1,true,true⟩,⟨0,9,(3,7),3,false,true⟩,⟨0,5,(2,8),2,false,false⟩,⟨0,5,(7,9),3,true,false⟩,⟨0,9,(0,4),0,false,true⟩,⟨0,5,(4,6),4,false,false⟩,⟨0,5,(1,9),1,false,false⟩,⟨0,9,(6,10),2,true,true⟩,⟨0,5,(5,7),5,true,false⟩,⟨0,9,(1,5),1,false,true⟩,⟨0,5,(2,10),2,true,true⟩],by constructor <;> decide +kernel⟩,
  .unique ⟨p15,cover15,check15⟩,
  .unique ⟨p16,cover16,check16⟩,
  .unique ⟨p17,cover17,check17⟩,
  .unique ⟨p18,cover18,check18⟩,
]
private theorem allProfiles : C8FastRimProfiles.normalized 12 3=cells.map profile := by decide +kernel

theorem bound12At3 {n : Nat} (G : Graph n) (f : Fin 12 → Fin n) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast 13) (avoid : ¬ContainsExact G 8) (x : Fin n)
    (away : ∀ i,x≠f i) (hits : 3≤G.neighbourCountOn f x) : (G.induced f).edgeCount≤22 :=
  actual G f (by decide) once rim longest avoid x away (by decide) hits
    sharedRows12 sharedCheck12 cells (allProfiles ▸ List.Subset.refl _)

#print axioms bound12At3
end Erdos556External.C8MixedRimCover
