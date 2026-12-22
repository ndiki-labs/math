module
import all C8RimWitness20At6Part01
import all C8RimWitness20At6Part02
import all C8RimWitness20At6Part03
import all C8RimWitness20At6Part04
import all C8MixedRimCover
import all C8SharedRim20

/-! Christian Hissibini, private. Checked attachment certificate schedule. -/
namespace Erdos556External.C8MixedRimCover
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def p128 : List (Fin 20) := [0,8,10,13,15,18]
private def cover128 : C8AdaptiveRimCover.Plan 20 := ⟨[⟨0,8,(0,3),0,false,true⟩,⟨8,18,(0,5),3,true,false⟩,⟨8,15,(0,8),0,false,false⟩,⟨13,18,(0,10),3,true,false⟩,⟨8,18,(0,11),3,false,false⟩,⟨15,18,(0,12),3,true,false⟩,⟨0,10,(0,15),0,false,false⟩,⟨13,18,(0,16),3,false,false⟩,⟨0,13,(0,18),0,false,false⟩,⟨0,8,(1,4),1,false,true⟩,⟨8,18,(1,6),2,true,false⟩,⟨0,13,(1,9),1,false,true⟩,⟨8,18,(1,10),2,false,false⟩,⟨13,18,(1,11),2,true,false⟩,⟨10,18,(1,12),2,false,false⟩,⟨15,18,(1,13),2,true,false⟩,⟨13,18,(1,15),2,false,false⟩,⟨15,18,(1,17),2,false,false⟩,⟨0,15,(1,19),1,false,false⟩,⟨0,8,(2,5),2,false,true⟩,⟨8,18,(2,7),1,true,false⟩,⟨0,13,(2,10),2,false,true⟩,⟨10,18,(2,11),1,false,false⟩,⟨13,18,(2,12),1,true,false⟩,⟨0,10,(2,13),2,false,false⟩,⟨15,18,(2,14),1,true,false⟩,⟨15,18,(2,16),1,false,false⟩,⟨0,15,(2,18),2,false,false⟩,⟨0,8,(3,6),3,false,true⟩,⟨8,18,(3,8),0,false,false⟩,⟨0,13,(3,11),3,false,true⟩,⟨0,10,(3,12),3,false,false⟩,⟨13,18,(3,13),0,false,false⟩,⟨15,18,(3,15),0,false,false⟩,⟨0,15,(3,17),3,false,false⟩,⟨8,18,(3,18),5,true,false⟩,⟨0,8,(4,7),4,false,true⟩,⟨8,10,(4,9),4,true,true⟩,⟨8,13,(4,12),4,true,true⟩,⟨8,15,(4,14),4,true,true⟩,⟨8,15,(4,16),4,true,false⟩,⟨8,18,(4,19),4,true,false⟩,⟨0,8,(5,8),5,false,false⟩,⟨0,10,(5,10),5,false,false⟩,⟨8,13,(5,11),3,true,true⟩,⟨10,13,(5,13),5,true,false⟩,⟨10,15,(5,15),5,true,false⟩,⟨8,18,(5,16),3,true,true⟩,⟨8,15,(5,17),3,true,false⟩,⟨8,13,(6,10),2,true,true⟩,⟨10,13,(6,12),4,true,true⟩,⟨10,15,(6,14),4,true,true⟩,⟨8,18,(6,15),2,true,true⟩,⟨10,15,(6,16),4,true,false⟩,⟨10,18,(6,17),4,true,true⟩,⟨8,15,(6,18),2,true,false⟩,⟨8,13,(7,9),1,true,true⟩,⟨10,13,(7,11),3,true,true⟩,⟨10,15,(7,13),3,true,true⟩,⟨10,13,(7,15),3,true,false⟩,⟨10,18,(7,16),3,true,true⟩,⟨10,15,(7,17),3,true,false⟩,⟨0,10,(7,18),2,true,true⟩,⟨8,15,(7,19),1,true,false⟩,⟨8,15,(8,10),0,false,true⟩,⟨10,15,(8,12),2,true,true⟩,⟨8,18,(8,13),0,false,true⟩,⟨10,13,(8,16),2,true,false⟩,⟨0,10,(8,17),3,true,true⟩,⟨13,18,(8,18),5,true,false⟩,⟨10,15,(9,11),1,true,true⟩,⟨13,15,(9,14),4,true,true⟩,⟨13,18,(9,17),4,true,true⟩,⟨13,18,(9,19),4,true,false⟩,⟨8,15,(10,12),2,false,true⟩,⟨10,18,(10,13),0,false,true⟩,⟨8,18,(10,15),2,false,true⟩,⟨13,18,(10,16),3,true,true⟩,⟨15,18,(10,18),5,true,false⟩,⟨8,15,(11,13),3,false,true⟩,⟨10,18,(11,14),1,false,true⟩,⟨13,18,(11,15),2,true,true⟩,⟨8,18,(11,16),3,false,true⟩,⟨15,18,(11,17),4,true,true⟩,⟨15,18,(11,19),4,true,false⟩,⟨13,18,(12,14),1,true,true⟩,⟨10,18,(12,15),2,false,true⟩,⟨15,18,(12,16),3,true,true⟩,⟨8,18,(12,17),4,false,true⟩,⟨10,15,(12,18),2,false,false⟩,⟨8,15,(13,15),5,false,false⟩,⟨10,18,(13,16),3,false,true⟩,⟨10,15,(13,17),3,false,false⟩,⟨8,18,(13,18),5,false,false⟩,⟨10,15,(14,16),4,false,false⟩,⟨10,18,(14,17),4,false,true⟩,⟨13,15,(14,19),1,false,false⟩,⟨0,13,(15,17),3,true,false⟩,⟨10,18,(15,18),5,false,false⟩,⟨0,13,(16,18),2,true,false⟩,⟨13,18,(17,19),4,false,false⟩],[
  ([(14,18)],[]),
  ([(10,14)],[]),
  ([(8,14)],[]),
  ([(13,19)],[]),
  ([(9,15)],[]),
  ([(9,13)],[]),
  ([(0,14)],[]),
  ([(15,19)],[]),
  ([(0,9),(6,9)],[.inl ((0,9),(6,9),C8RimCover.word 0 1 2 3 4 5 6 9)]),
  ([(10,19),(16,19)],[.inl ((10,19),(16,19),C8RimCover.word 10 11 12 13 14 15 16 19)]),
  ([(8,19),(2,19)],[.inl ((8,19),(2,19),C8RimCover.word 2 3 4 5 6 7 8 19)]),
  ([(5,7),(0,6)],[.inl ((5,7),(0,6),C8RimCover.word 0 1 2 3 4 5 7 6)]),
  ([(6,8),(1,7)],[.inl ((6,8),(1,7),C8RimCover.word 1 2 3 4 5 6 8 7)]),
  ([(0,2)],[]),
  ([(2,4),(3,9)],[.inl ((2,4),(3,9),C8RimCover.word 2 3 9 8 7 6 5 4)]),
  ([(5,9),(2,6)],[.inl ((5,9),(2,6),C8RimCover.word 2 3 4 5 9 8 7 6)]),
  ([(3,19)],[]),
  ([(1,3),(2,8)],[.inl ((1,3),(2,8),C8RimCover.word 1 2 8 7 6 5 4 3)]),
  ([(0,4),(3,7)],[.inl ((0,4),(3,7),C8RimCover.word 0 1 2 3 7 6 5 4)]),
  ([(1,5),(4,8)],[.inl ((1,5),(4,8),C8RimCover.word 1 2 3 4 8 7 6 5)]),
  ([(9,18),(9,12)],[.inl ((9,18),(9,12),C8RimCover.word 12 13 14 15 16 17 18 9)]),
  ([(4,10),(3,5)],[.inl ((4,10),(3,5),C8RimCover.word 3 4 10 9 8 7 6 5)]),
  ([(4,18)],[]),
  ([(5,19),(4,6)],[.inl ((5,19),(4,6),C8RimCover.word 5 6 4 3 2 1 0 19)]),
  ([(7,12),(3,14)],[.inl ((7,12),(3,14),C8RimCover.word 3 4 5 6 7 12 13 14)]),
  ([(0,17),(4,15)],[.inl ((0,17),(4,15),C8RimCover.word 0 1 2 3 4 15 16 17)]),
  ([(6,11)],[]),
  ([(1,18)],[]),
  ([(2,17),(5,14)],[.inl ((2,17),(5,14),C8RimCover.word 2 3 4 5 14 15 16 17)]),
  ([(7,10),(4,13)],[.inl ((7,10),(4,13),C8RimCover.word 4 5 6 7 10 11 12 13)]),
  ([(8,11)],[]),
  ([(1,16)],[]),
]⟩
private theorem check128 : C8AdaptiveRimCover.Checked p128 cover128 53 := by
  constructor <;> decide +kernel

private def p129 : List (Fin 20) := [0,8,11,13,15,18]
private def cover129 : C8AdaptiveRimCover.Plan 20 := ⟨[⟨0,8,(0,3),0,false,true⟩,⟨8,18,(0,5),3,true,false⟩,⟨0,11,(0,6),0,false,true⟩,⟨11,18,(0,8),3,true,false⟩,⟨13,18,(0,10),3,true,false⟩,⟨11,15,(0,11),0,false,false⟩,⟨15,18,(0,12),3,true,false⟩,⟨11,18,(0,14),3,false,false⟩,⟨13,18,(0,16),3,false,false⟩,⟨0,13,(0,18),0,false,false⟩,⟨0,8,(1,4),1,false,true⟩,⟨8,18,(1,6),2,true,false⟩,⟨0,11,(1,7),1,false,true⟩,⟨11,18,(1,9),2,true,false⟩,⟨8,18,(1,10),2,false,false⟩,⟨13,18,(1,11),2,true,false⟩,⟨0,8,(1,12),1,false,false⟩,⟨15,18,(1,13),2,true,false⟩,⟨13,18,(1,15),2,false,false⟩,⟨15,18,(1,17),2,false,false⟩,⟨0,15,(1,19),1,false,false⟩,⟨0,8,(2,5),2,false,true⟩,⟨8,18,(2,7),1,true,false⟩,⟨0,11,(2,8),2,false,true⟩,⟨11,18,(2,10),1,true,false⟩,⟨0,8,(2,11),2,false,false⟩,⟨13,18,(2,12),1,true,false⟩,⟨15,18,(2,14),1,true,false⟩,⟨15,18,(2,16),1,false,false⟩,⟨0,15,(2,18),2,false,false⟩,⟨0,8,(3,6),3,false,true⟩,⟨8,18,(3,8),0,false,false⟩,⟨0,11,(3,9),3,false,true⟩,⟨11,18,(3,11),0,false,false⟩,⟨13,18,(3,13),0,false,false⟩,⟨15,18,(3,15),0,false,false⟩,⟨0,15,(3,17),3,false,false⟩,⟨8,18,(3,18),5,true,false⟩,⟨0,8,(4,7),4,false,true⟩,⟨0,8,(4,9),4,false,false⟩,⟨8,11,(4,10),4,true,true⟩,⟨8,13,(4,12),4,true,true⟩,⟨8,15,(4,14),4,true,true⟩,⟨8,15,(4,16),4,true,false⟩,⟨8,18,(4,19),4,true,false⟩,⟨0,8,(5,8),5,false,false⟩,⟨8,11,(5,9),3,true,true⟩,⟨8,13,(5,11),3,true,true⟩,⟨8,15,(5,13),3,true,true⟩,⟨8,13,(5,15),3,true,false⟩,⟨8,18,(5,16),3,true,true⟩,⟨8,15,(5,17),3,true,false⟩,⟨8,13,(6,10),2,true,true⟩,⟨8,15,(6,12),2,true,true⟩,⟨8,11,(6,14),2,true,false⟩,⟨11,15,(6,15),5,true,false⟩,⟨8,13,(6,16),2,true,false⟩,⟨0,8,(6,17),3,true,true⟩,⟨11,18,(6,18),5,true,false⟩,⟨8,13,(7,9),1,true,true⟩,⟨8,15,(7,11),1,true,true⟩,⟨11,13,(7,12),4,true,true⟩,⟨8,11,(7,15),1,true,false⟩,⟨11,15,(7,16),4,true,false⟩,⟨11,18,(7,17),4,true,true⟩,⟨11,18,(7,19),4,true,false⟩,⟨8,15,(8,10),0,false,true⟩,⟨11,15,(8,13),3,true,true⟩,⟨11,18,(8,16),3,true,true⟩,⟨11,15,(8,17),3,true,false⟩,⟨13,18,(8,18),5,true,false⟩,⟨8,15,(9,11),1,false,true⟩,⟨11,15,(9,12),2,true,true⟩,⟨13,15,(9,14),4,true,true⟩,⟨11,18,(9,15),2,true,true⟩,⟨13,18,(9,17),4,true,true⟩,⟨11,15,(9,18),2,true,false⟩,⟨13,18,(9,19),4,true,false⟩,⟨8,15,(10,12),2,false,true⟩,⟨11,18,(10,14),1,true,true⟩,⟨8,18,(10,15),2,false,true⟩,⟨13,18,(10,16),3,true,true⟩,⟨15,18,(10,18),5,true,false⟩,⟨11,15,(10,19),1,true,false⟩,⟨11,18,(11,13),0,false,true⟩,⟨13,18,(11,15),2,true,true⟩,⟨8,18,(11,16),3,false,true⟩,⟨15,18,(11,17),4,true,true⟩,⟨15,18,(11,19),4,true,false⟩,⟨13,18,(12,14),1,true,true⟩,⟨15,18,(12,16),3,true,true⟩,⟨11,13,(12,17),1,false,false⟩,⟨0,15,(12,18),2,true,true⟩,⟨11,18,(13,15),2,false,true⟩,⟨0,15,(13,17),3,true,true⟩,⟨11,15,(13,18),2,false,false⟩,⟨11,18,(14,16),3,false,true⟩,⟨11,15,(14,17),3,false,false⟩,⟨0,11,(14,18),2,true,false⟩,⟨13,15,(14,19),1,false,false⟩,⟨11,18,(15,17),4,false,true⟩,⟨11,18,(15,19),4,false,false⟩,⟨11,18,(16,18),5,false,false⟩,⟨13,18,(17,19),4,false,false⟩],[
  ([(12,15)],[]),
  ([(2,4)],[]),
  ([(5,7)],[]),
  ([(0,2)],[]),
  ([(8,12)],[]),
  ([(8,14)],[]),
  ([(1,3)],[]),
  ([(13,19)],[]),
  ([(9,13)],[]),
  ([(8,19),(2,19)],[.inl ((8,19),(2,19),C8RimCover.word 2 3 4 5 6 7 8 19)]),
  ([(11,14),(5,14)],[.inl ((11,14),(5,14),C8RimCover.word 5 6 7 8 9 10 11 14)]),
  ([(6,8),(7,13)],[.inl ((6,8),(7,13),C8RimCover.word 6 7 13 12 11 10 9 8)]),
  ([(1,5),(4,8)],[.inl ((1,5),(4,8),C8RimCover.word 1 2 3 4 8 7 6 5)]),
  ([(4,6),(5,19)],[.inl ((4,6),(5,19),C8RimCover.word 5 6 4 3 2 1 0 19)]),
  ([(3,5),(4,18)],[.inl ((3,5),(4,18),C8RimCover.word 4 5 3 2 1 0 19 18)]),
  ([(0,4),(3,7)],[.inl ((0,4),(3,7),C8RimCover.word 0 1 2 3 7 6 5 4)]),
  ([(3,19),(2,6)],[.inl ((3,19),(2,6),C8RimCover.word 3 4 5 6 2 1 0 19)]),
  ([(7,10),(4,13)],[.inl ((7,10),(4,13),C8RimCover.word 4 5 6 7 10 11 12 13)]),
  ([(8,11),(3,12)],[.inl ((8,11),(3,12),C8RimCover.word 3 4 5 6 7 8 11 12)]),
  ([(1,16)],[]),
  ([(6,9),(0,9)],[.inl ((6,9),(0,9),C8RimCover.word 0 1 2 3 4 5 6 9)]),
  ([(10,13),(6,11)],[.inl ((10,13),(6,11),C8RimCover.word 6 7 8 9 10 13 12 11)]),
  ([(0,15),(13,16)],[.inl ((0,15),(13,16),C8RimCover.word 13 14 15 0 19 18 17 16)]),
  ([(2,17),(15,18)],[.inl ((2,17),(15,18),C8RimCover.word 15 16 17 2 1 0 19 18)]),
  ([(7,18),(1,18),(4,15)],[.inl ((7,18),(1,18),C8RimCover.word 1 2 3 4 5 6 7 18),.inl ((7,18),(4,15),C8RimCover.word 4 5 6 7 18 17 16 15),.inl ((1,18),(4,15),C8RimCover.word 1 2 3 4 15 16 17 18)]),
  ([(5,10),(2,13)],[.inl ((5,10),(2,13),C8RimCover.word 2 3 4 5 10 11 12 13)]),
  ([(16,19),(3,14)],[.inl ((16,19),(3,14),C8RimCover.word 14 15 16 19 0 1 2 3)]),
  ([(0,17)],[]),
]⟩
private theorem check129 : C8AdaptiveRimCover.Checked p129 cover129 53 := by
  constructor <;> decide +kernel

private def p131 : List (Fin 20) := [0,9,11,13,16,18]
private def cover131 : C8AdaptiveRimCover.Plan 20 := ⟨[⟨0,9,(0,4),0,false,true⟩,⟨9,18,(0,6),3,true,false⟩,⟨11,18,(0,8),3,true,false⟩,⟨13,18,(0,10),3,true,false⟩,⟨0,16,(0,11),0,false,true⟩,⟨13,16,(0,12),1,true,false⟩,⟨13,16,(0,14),1,false,false⟩,⟨13,18,(0,16),3,false,false⟩,⟨0,13,(0,18),0,false,false⟩,⟨0,9,(1,5),1,false,true⟩,⟨9,18,(1,7),2,true,false⟩,⟨11,18,(1,9),2,true,false⟩,⟨13,18,(1,11),2,true,false⟩,⟨0,16,(1,12),1,false,true⟩,⟨13,16,(1,13),0,false,false⟩,⟨13,18,(1,15),2,false,false⟩,⟨0,13,(1,17),1,false,false⟩,⟨0,9,(2,6),2,false,true⟩,⟨9,18,(2,8),1,true,false⟩,⟨11,18,(2,10),1,true,false⟩,⟨13,18,(2,12),1,true,false⟩,⟨0,16,(2,13),2,false,true⟩,⟨13,18,(2,14),1,false,false⟩,⟨0,13,(2,16),2,false,false⟩,⟨16,18,(2,17),1,false,false⟩,⟨0,16,(2,19),2,false,false⟩,⟨0,9,(3,7),3,false,true⟩,⟨9,18,(3,9),0,false,false⟩,⟨11,18,(3,11),0,false,false⟩,⟨13,18,(3,13),0,false,false⟩,⟨0,16,(3,14),3,false,true⟩,⟨0,13,(3,15),3,false,false⟩,⟨0,16,(3,18),3,false,false⟩,⟨0,9,(4,8),4,false,true⟩,⟨0,11,(4,10),4,false,true⟩,⟨0,13,(4,12),4,false,true⟩,⟨9,13,(4,13),5,true,false⟩,⟨0,13,(4,14),4,false,false⟩,⟨0,16,(4,15),4,false,true⟩,⟨9,16,(4,16),5,true,false⟩,⟨9,18,(4,18),5,true,false⟩,⟨0,18,(4,19),4,false,false⟩,⟨0,9,(5,9),5,false,false⟩,⟨9,11,(5,10),4,true,true⟩,⟨0,11,(5,11),5,false,false⟩,⟨0,13,(5,13),5,false,false⟩,⟨9,13,(5,14),4,true,false⟩,⟨9,16,(5,15),4,true,true⟩,⟨0,16,(5,16),5,false,false⟩,⟨9,18,(5,17),4,true,true⟩,⟨9,18,(5,19),4,true,false⟩,⟨9,13,(6,11),3,true,true⟩,⟨9,16,(6,14),3,true,true⟩,⟨9,13,(6,15),3,true,false⟩,⟨11,16,(6,16),5,true,false⟩,⟨11,18,(6,18),5,true,false⟩,⟨9,13,(7,10),2,true,true⟩,⟨11,13,(7,12),4,true,true⟩,⟨9,16,(7,13),2,true,true⟩,⟨11,16,(7,15),4,true,true⟩,⟨9,13,(7,16),2,true,false⟩,⟨11,18,(7,17),4,true,true⟩,⟨11,18,(7,19),4,true,false⟩,⟨9,16,(8,12),1,true,true⟩,⟨11,16,(8,14),3,true,true⟩,⟨13,16,(8,16),5,true,false⟩,⟨9,13,(8,17),1,true,false⟩,⟨13,18,(8,18),5,true,false⟩,⟨9,16,(9,11),0,false,true⟩,⟨11,16,(9,13),2,true,true⟩,⟨13,16,(9,15),4,true,true⟩,⟨13,18,(9,17),4,true,true⟩,⟨9,13,(9,18),0,false,false⟩,⟨13,18,(9,19),4,true,false⟩,⟨11,16,(10,12),1,true,true⟩,⟨13,16,(10,14),3,true,true⟩,⟨9,11,(10,15),1,false,false⟩,⟨13,18,(10,16),3,true,true⟩,⟨13,16,(10,18),3,true,false⟩,⟨11,18,(11,13),0,false,true⟩,⟨13,18,(11,15),2,true,true⟩,⟨9,13,(11,16),2,false,false⟩,⟨0,13,(11,17),3,true,true⟩,⟨13,16,(11,19),2,true,false⟩,⟨13,18,(12,14),1,true,true⟩,⟨9,13,(12,15),3,false,false⟩,⟨9,18,(12,16),3,false,true⟩,⟨16,18,(12,17),4,true,true⟩,⟨9,16,(12,18),3,false,false⟩,⟨11,18,(13,15),2,false,true⟩,⟨9,18,(13,17),4,false,true⟩,⟨0,16,(13,18),2,true,true⟩,⟨11,16,(13,19),2,false,false⟩,⟨11,18,(14,16),3,false,true⟩,⟨0,16,(14,17),3,true,true⟩,⟨11,16,(14,18),3,false,false⟩,⟨0,18,(14,19),1,true,true⟩,⟨11,18,(15,17),4,false,true⟩,⟨13,16,(15,19),2,false,false⟩,⟨11,18,(16,18),5,false,false⟩,⟨13,18,(17,19),4,false,false⟩],[
  ([(4,6)],[]),
  ([(6,8)],[]),
  ([(6,10)],[]),
  ([(3,19)],[]),
  ([(7,9)],[]),
  ([(0,2)],[]),
  ([(1,3)],[]),
  ([(1,19)],[]),
  ([(2,18)],[]),
  ([(8,10)],[]),
  ([(3,5)],[]),
  ([(7,11)],[]),
  ([(16,19),(10,19)],[.inl ((16,19),(10,19),C8RimCover.word 10 11 12 13 14 15 16 19)]),
  ([(15,18)],[]),
  ([(10,13)],[]),
  ([(11,14)],[]),
  ([(5,7),(6,12)],[.inl ((5,7),(6,12),C8RimCover.word 5 6 12 11 10 9 8 7)]),
  ([(3,17),(2,4)],[.inl ((3,17),(2,4),C8RimCover.word 3 4 2 1 0 19 18 17)]),
  ([(9,12),(3,12)],[.inl ((9,12),(3,12),C8RimCover.word 3 4 5 6 7 8 9 12)]),
  ([(0,17),(6,17)],[.inl ((0,17),(6,17),C8RimCover.word 0 1 2 3 4 5 6 17)]),
  ([(8,11),(4,9)],[.inl ((8,11),(4,9),C8RimCover.word 4 5 6 7 8 11 10 9)]),
  ([(2,7),(6,9)],[.inl ((2,7),(6,9),C8RimCover.word 2 3 4 5 6 9 8 7)]),
  ([(13,16),(0,15)],[.inl ((13,16),(0,15),C8RimCover.word 13 14 15 0 19 18 17 16)]),
  ([(1,18),(7,18)],[.inl ((1,18),(7,18),C8RimCover.word 1 2 3 4 5 6 7 18)]),
  ([(8,13),(8,19)],[.inl ((8,13),(8,19),C8RimCover.word 13 14 15 16 17 18 19 8)]),
  ([(9,14),(0,9)],[.inl ((9,14),(0,9),C8RimCover.word 14 15 16 17 18 19 0 9)]),
  ([(0,3),(1,16)],[.inl ((0,3),(1,16),C8RimCover.word 1 2 3 0 19 18 17 16)]),
  ([(2,5),(2,11)],[.inl ((2,5),(2,11),C8RimCover.word 5 6 7 8 9 10 11 2)]),
  ([(1,6),(5,8)],[.inl ((1,6),(5,8),C8RimCover.word 1 2 3 4 5 8 7 6)]),
  ([(3,6),(1,10)],[.inl ((3,6),(1,10),C8RimCover.word 1 2 3 6 7 8 9 10)]),
  ([(1,4),(3,8)],[.inl ((1,4),(3,8),C8RimCover.word 1 2 3 8 7 6 5 4)]),
  ([(0,5),(4,7)],[.inl ((0,5),(4,7),C8RimCover.word 0 1 2 3 4 7 6 5)]),
]⟩
private theorem check131 : C8AdaptiveRimCover.Checked p131 cover131 53 := by
  constructor <;> decide +kernel

def part20At6n3 : List (Cell sharedRows20 53) := [
  .unique ⟨p128,cover128,check128⟩,
  .unique ⟨p129,cover129,check129⟩,
  .shared (C8CertifiedRimRecords.assemble sharedRows20 53 [0,8,11,13,16,18] [C8CertifiedRimRecords.w20at6_717,C8CertifiedRimRecords.w20at6_675,C8CertifiedRimRecords.w20at6_146,C8CertifiedRimRecords.w20at6_603,C8CertifiedRimRecords.w20at6_676,C8CertifiedRimRecords.w20at6_703,C8CertifiedRimRecords.w20at6_150,C8CertifiedRimRecords.w20at6_677,C8CertifiedRimRecords.w20at6_719,C8CertifiedRimRecords.w20at6_593,C8CertifiedRimRecords.w20at6_726,C8CertifiedRimRecords.w20at6_595,C8CertifiedRimRecords.w20at6_692,C8CertifiedRimRecords.w20at6_727,C8CertifiedRimRecords.w20at6_728,C8CertifiedRimRecords.w20at6_546,C8CertifiedRimRecords.w20at6_730,C8CertifiedRimRecords.w20at6_548,C8CertifiedRimRecords.w20at6_611,C8CertifiedRimRecords.w20at6_704,C8CertifiedRimRecords.w20at6_612,C8CertifiedRimRecords.w20at6_600,C8CertifiedRimRecords.w20at6_733,C8CertifiedRimRecords.w20at6_602,C8CertifiedRimRecords.w20at6_722,C8CertifiedRimRecords.w20at6_695,C8CertifiedRimRecords.w20at6_723,C8CertifiedRimRecords.w20at6_426,C8CertifiedRimRecords.w20at6_725,C8CertifiedRimRecords.w20at6_623,C8CertifiedRimRecords.w20at6_735,C8CertifiedRimRecords.w20at6_736,C8CertifiedRimRecords.w20at6_737,C8CertifiedRimRecords.w20at6_428,C8CertifiedRimRecords.w20at6_640,C8CertifiedRimRecords.w20at6_641,C8CertifiedRimRecords.w20at6_738,C8CertifiedRimRecords.w20at6_739,C8CertifiedRimRecords.w20at6_740,C8CertifiedRimRecords.w20at6_450,C8CertifiedRimRecords.w20at6_451,C8CertifiedRimRecords.w20at6_642,C8CertifiedRimRecords.w20at6_453,C8CertifiedRimRecords.w20at6_644,C8CertifiedRimRecords.w20at6_645,C8CertifiedRimRecords.w20at6_854,C8CertifiedRimRecords.w20at6_869,C8CertifiedRimRecords.w20at6_870,C8CertifiedRimRecords.w20at6_871] (by decide +kernel) (by decide +kernel)),
  .unique ⟨p131,cover131,check131⟩,
]

end Erdos556External.C8MixedRimCover
