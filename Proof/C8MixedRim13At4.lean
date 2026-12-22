module
import all C8MixedRimCover
import all C8SharedRim13

/-! Christian Hissibini, private. Checked attachment certificate schedule. -/
namespace Erdos556External.C8MixedRimCover
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def p0 : List (Fin 13) := [0,2,5,10]
private def cover0 : C8AdaptiveRimCover.Plan 13 := ⟨[⟨5,10,(0,3),2,true,false⟩,⟨2,10,(0,4),2,false,false⟩,⟨0,10,(0,5),0,false,true⟩,⟨2,5,(0,8),2,true,false⟩,⟨5,10,(0,10),5,true,false⟩,⟨2,10,(1,3),1,false,false⟩,⟨5,10,(1,4),1,true,false⟩,⟨5,10,(1,6),1,false,false⟩,⟨5,10,(1,9),4,true,true⟩,⟨5,10,(1,11),4,true,false⟩,⟨0,5,(1,12),1,true,true⟩,⟨5,10,(2,5),0,false,false⟩,⟨0,10,(2,7),2,false,true⟩,⟨2,5,(2,10),0,false,false⟩,⟨0,5,(2,11),2,true,true⟩,⟨5,10,(2,12),3,true,false⟩,⟨2,10,(3,6),1,false,true⟩,⟨5,10,(3,7),2,true,true⟩,⟨0,10,(3,8),3,false,true⟩,⟨2,5,(3,12),3,true,true⟩,⟨5,10,(4,6),1,true,true⟩,⟨2,10,(4,7),2,false,true⟩,⟨2,5,(4,8),2,false,false⟩,⟨0,10,(4,9),4,false,true⟩,⟨2,10,(5,8),3,false,true⟩,⟨2,5,(5,10),5,true,false⟩,⟨2,10,(6,9),4,false,true⟩,⟨2,10,(6,11),4,false,false⟩,⟨2,10,(7,10),5,false,false⟩,⟨0,10,(7,11),2,true,true⟩,⟨2,5,(7,12),3,true,false⟩,⟨0,5,(8,11),2,true,false⟩,⟨5,10,(8,12),3,false,false⟩,⟨5,10,(9,11),4,false,false⟩,⟨0,5,(9,12),1,true,false⟩],[
  ([(6,10),(2,4),(0,2),(10,12)],[.inr ((6,10),(2,4),C8AdaptiveRow.word 0 1 2 4 5 6 10),.inr ((6,10),(0,2),C8AdaptiveRow.word 0 2 3 4 5 6 10),.inr ((6,10),(10,12),C8AdaptiveRow.word 2 1 0 12 10 6 5),.inr ((2,4),(0,2),C8AdaptiveRow.word 5 4 2 0 12 11 10),.inr ((2,4),(10,12),C8AdaptiveRow.word 5 4 2 1 0 12 10),.inr ((0,2),(10,12),C8AdaptiveRow.word 5 4 3 2 0 12 10)]),
  ([(5,9),(8,10),(0,11),(2,6)],[.inr ((5,9),(8,10),C8AdaptiveRow.word 0 12 11 10 8 9 5),.inr ((5,9),(0,11),C8AdaptiveRow.word 2 1 0 11 10 9 5),.inl ((5,9),(2,6),C8RimCover.word 2 3 4 5 9 8 7 6),.inr ((8,10),(0,11),C8AdaptiveRow.word 0 11 10 8 7 6 5),.inr ((8,10),(2,6),C8AdaptiveRow.word 0 1 2 6 7 8 10),.inr ((0,11),(2,6),C8AdaptiveRow.word 5 6 2 1 0 11 10)]),
  ([(1,5),(5,7),(7,9),(4,12)],[.inr ((1,5),(5,7),C8AdaptiveRow.word 0 1 5 7 8 9 10),.inr ((1,5),(7,9),C8AdaptiveRow.word 0 1 5 6 7 9 10),.inr ((1,5),(4,12),C8AdaptiveRow.word 0 1 5 4 12 11 10),.inr ((5,7),(7,9),C8AdaptiveRow.word 0 12 11 10 9 7 5),.inl ((5,7),(4,12),C8RimCover.word 4 5 7 8 9 10 11 12),.inl ((7,9),(4,12),C8RimCover.word 4 5 6 7 9 10 11 12)]),
  ([(1,10),(6,8),(3,11)],[.inr ((1,10),(6,8),C8AdaptiveRow.word 0 1 10 9 8 6 5),.inr ((1,10),(3,11),C8AdaptiveRow.word 0 1 10 11 3 4 5),.inl ((6,8),(3,11),C8RimCover.word 3 4 5 6 8 9 10 11)]),
  ([(3,5),(0,9)],[.inr ((3,5),(0,9),C8AdaptiveRow.word 5 3 2 1 0 9 10)]),
]⟩
private theorem check0 : C8AdaptiveRimCover.Checked p0 cover0 18 := by
  constructor <;> decide +kernel

private def p1 : List (Fin 13) := [0,3,5,8]
private def cover1 : C8AdaptiveRimCover.Plan 13 := ⟨[⟨3,8,(0,3),0,false,false⟩,⟨5,8,(0,5),0,false,false⟩,⟨5,8,(0,8),5,true,false⟩,⟨3,8,(0,10),3,true,false⟩,⟨0,8,(1,4),1,false,true⟩,⟨3,8,(1,5),2,true,true⟩,⟨5,8,(1,9),4,true,false⟩,⟨0,3,(1,10),3,true,true⟩,⟨3,8,(1,11),2,true,false⟩,⟨0,8,(1,12),1,false,false⟩,⟨3,8,(2,4),1,true,true⟩,⟨0,8,(2,5),2,false,true⟩,⟨5,8,(2,6),3,true,true⟩,⟨5,8,(2,10),3,true,false⟩,⟨0,8,(2,11),2,false,false⟩,⟨3,8,(2,12),1,true,false⟩,⟨0,8,(3,6),3,false,true⟩,⟨0,5,(3,7),3,false,false⟩,⟨0,3,(3,8),5,true,false⟩,⟨5,8,(3,11),2,true,false⟩,⟨0,5,(4,6),4,false,false⟩,⟨0,8,(4,7),4,false,true⟩,⟨3,5,(4,9),1,false,false⟩,⟨5,8,(4,12),1,true,false⟩,⟨0,8,(5,8),5,false,false⟩,⟨0,3,(5,10),3,true,false⟩,⟨0,5,(6,9),4,true,false⟩,⟨3,8,(6,10),3,false,false⟩,⟨0,3,(6,11),2,true,false⟩,⟨3,8,(7,9),4,false,false⟩,⟨0,5,(7,10),3,true,false⟩,⟨5,8,(7,11),2,false,false⟩,⟨3,8,(7,12),4,true,true⟩,⟨3,8,(8,11),5,true,false⟩,⟨3,8,(9,12),4,true,false⟩],[
  ([(8,12),(0,2),(0,11),(6,8)],[.inr ((8,12),(0,2),C8AdaptiveRow.word 5 4 3 2 0 12 8),.inr ((8,12),(0,11),C8AdaptiveRow.word 0 11 12 8 7 6 5),.inr ((8,12),(6,8),C8AdaptiveRow.word 0 12 8 6 5 4 3),.inr ((0,2),(0,11),C8AdaptiveRow.word 3 2 0 11 10 9 8),.inr ((0,2),(6,8),C8AdaptiveRow.word 0 2 3 4 5 6 8),.inr ((0,11),(6,8),C8AdaptiveRow.word 0 11 10 9 8 6 5)]),
  ([(0,9),(5,7),(1,3),(8,10)],[.inr ((0,9),(5,7),C8AdaptiveRow.word 0 9 8 7 5 4 3),.inr ((0,9),(1,3),C8AdaptiveRow.word 5 4 3 1 0 9 8),.inr ((0,9),(8,10),C8AdaptiveRow.word 0 9 10 8 7 6 5),.inr ((5,7),(1,3),C8AdaptiveRow.word 0 1 3 4 5 7 8),.inr ((5,7),(8,10),C8AdaptiveRow.word 0 12 11 10 8 7 5),.inr ((1,3),(8,10),C8AdaptiveRow.word 3 1 0 12 11 10 8)]),
  ([(0,4),(1,6),(3,5)],[.inr ((0,4),(1,6),C8AdaptiveRow.word 0 4 3 2 1 6 5),.inr ((0,4),(3,5),C8AdaptiveRow.word 0 4 3 5 6 7 8),.inr ((1,6),(3,5),C8AdaptiveRow.word 5 3 2 1 6 7 8)]),
  ([(4,8),(2,7),(9,11)],[.inr ((4,8),(2,7),C8AdaptiveRow.word 0 1 2 7 8 4 3),.inr ((4,8),(9,11),C8AdaptiveRow.word 0 12 11 9 8 4 3),.inl ((2,7),(9,11),C8RimCover.word 7 8 9 11 12 0 1 2)]),
  ([(3,12),(10,12),(5,9)],[.inr ((3,12),(10,12),C8AdaptiveRow.word 5 4 3 12 10 9 8),.inr ((3,12),(5,9),C8AdaptiveRow.word 0 12 3 4 5 9 8),.inr ((10,12),(5,9),C8AdaptiveRow.word 0 12 10 9 5 4 3)]),
]⟩
private theorem check1 : C8AdaptiveRimCover.Checked p1 cover1 18 := by
  constructor <;> decide +kernel

private def p2 : List (Fin 13) := [0,3,8,11]
private def cover2 : C8AdaptiveRimCover.Plan 13 := ⟨[⟨3,8,(0,3),0,false,false⟩,⟨8,11,(0,5),3,true,false⟩,⟨0,3,(0,8),0,false,false⟩,⟨3,11,(0,9),3,true,true⟩,⟨3,8,(0,10),3,true,false⟩,⟨0,8,(1,4),1,false,true⟩,⟨3,11,(1,5),2,false,false⟩,⟨8,11,(1,6),2,true,false⟩,⟨8,11,(1,10),2,false,false⟩,⟨3,8,(1,11),2,true,false⟩,⟨0,8,(1,12),1,false,false⟩,⟨3,11,(2,4),1,false,false⟩,⟨0,8,(2,5),2,false,true⟩,⟨0,3,(2,6),2,false,false⟩,⟨8,11,(2,7),1,true,false⟩,⟨0,8,(2,11),2,false,false⟩,⟨3,8,(2,12),1,true,false⟩,⟨3,11,(3,6),0,false,true⟩,⟨8,11,(3,8),0,false,false⟩,⟨8,11,(3,11),5,true,false⟩,⟨3,11,(4,7),1,false,true⟩,⟨0,8,(4,9),4,false,false⟩,⟨8,11,(4,12),4,true,false⟩,⟨3,11,(5,8),2,false,true⟩,⟨8,11,(5,9),3,true,true⟩,⟨0,3,(5,10),3,true,false⟩,⟨3,11,(6,9),3,false,true⟩,⟨3,8,(6,10),3,false,false⟩,⟨0,3,(6,11),2,true,false⟩,⟨3,8,(7,9),4,false,false⟩,⟨3,11,(7,10),4,false,true⟩,⟨3,11,(7,12),4,false,false⟩,⟨3,11,(8,11),5,false,false⟩,⟨3,8,(9,12),4,true,false⟩,⟨3,11,(10,12),4,true,true⟩],[
  ([(4,8),(0,11),(0,2),(9,11)],[.inr ((4,8),(0,11),C8AdaptiveRow.word 0 11 10 9 8 4 3),.inr ((4,8),(0,2),C8AdaptiveRow.word 8 4 3 2 0 12 11),.inr ((4,8),(9,11),C8AdaptiveRow.word 0 12 11 9 8 4 3),.inr ((0,11),(0,2),C8AdaptiveRow.word 3 2 0 11 10 9 8),.inr ((0,11),(9,11),C8AdaptiveRow.word 3 2 1 0 11 9 8),.inr ((0,2),(9,11),C8AdaptiveRow.word 3 2 0 12 11 9 8)]),
  ([(3,7),(8,10),(6,8),(0,4)],[.inr ((3,7),(8,10),C8AdaptiveRow.word 0 12 11 10 8 7 3),.inr ((3,7),(6,8),C8AdaptiveRow.word 0 1 2 3 7 6 8),.inl ((3,7),(0,4),C8RimCover.word 0 1 2 3 7 6 5 4),.inr ((8,10),(6,8),C8AdaptiveRow.word 3 4 5 6 8 10 11),.inr ((8,10),(0,4),C8AdaptiveRow.word 3 4 0 12 11 10 8),.inr ((6,8),(0,4),C8AdaptiveRow.word 8 6 5 4 0 12 11)]),
  ([(3,12),(5,7),(3,5),(2,10)],[.inr ((3,12),(5,7),C8AdaptiveRow.word 0 12 3 4 5 7 8),.inr ((3,12),(3,5),C8AdaptiveRow.word 0 12 3 5 6 7 8),.inr ((3,12),(2,10),C8AdaptiveRow.word 0 1 2 10 11 12 3),.inr ((5,7),(3,5),C8AdaptiveRow.word 0 1 2 3 5 7 8),.inl ((5,7),(2,10),C8RimCover.word 2 3 4 5 7 8 9 10),.inl ((3,5),(2,10),C8RimCover.word 2 3 5 6 7 8 9 10)]),
  ([(8,12),(1,9),(4,6)],[.inr ((8,12),(1,9),C8AdaptiveRow.word 0 1 9 10 11 12 8),.inr ((8,12),(4,6),C8AdaptiveRow.word 0 12 8 7 6 4 3),.inl ((1,9),(4,6),C8RimCover.word 1 2 3 4 6 7 8 9)]),
  ([(1,3),(7,11)],[.inr ((1,3),(7,11),C8AdaptiveRow.word 3 1 0 12 11 7 8)]),
]⟩
private theorem check2 : C8AdaptiveRimCover.Checked p2 cover2 18 := by
  constructor <;> decide +kernel

private def p3 : List (Fin 13) := [0,5,8,10]
private def cover3 : C8AdaptiveRimCover.Plan 13 := ⟨[⟨5,10,(0,3),2,true,false⟩,⟨5,8,(0,5),0,false,false⟩,⟨5,8,(0,8),5,true,false⟩,⟨5,10,(0,10),5,true,false⟩,⟨5,10,(1,4),1,true,false⟩,⟨5,10,(1,6),1,false,false⟩,⟨8,10,(1,9),1,false,false⟩,⟨5,10,(1,11),4,true,false⟩,⟨0,8,(1,12),1,false,false⟩,⟨5,10,(2,5),0,false,false⟩,⟨5,8,(2,6),3,true,true⟩,⟨0,10,(2,7),2,false,true⟩,⟨5,8,(2,10),3,true,false⟩,⟨0,8,(2,11),2,false,false⟩,⟨5,10,(2,12),3,true,false⟩,⟨0,8,(3,6),3,false,true⟩,⟨5,10,(3,7),2,true,true⟩,⟨0,10,(3,8),3,false,true⟩,⟨5,8,(3,11),2,true,false⟩,⟨0,10,(3,12),3,false,false⟩,⟨5,10,(4,6),1,true,true⟩,⟨0,8,(4,7),4,false,true⟩,⟨8,10,(4,9),4,true,true⟩,⟨5,8,(4,12),1,true,false⟩,⟨0,8,(5,8),5,false,false⟩,⟨0,10,(5,10),5,false,false⟩,⟨0,5,(6,9),4,true,false⟩,⟨0,8,(6,10),3,true,true⟩,⟨0,8,(7,9),4,true,true⟩,⟨0,5,(7,10),3,true,false⟩,⟨5,8,(7,11),2,false,false⟩,⟨0,5,(8,11),2,true,false⟩,⟨5,10,(8,12),3,false,false⟩,⟨5,10,(9,11),4,false,false⟩,⟨0,5,(9,12),1,true,false⟩],[
  ([(5,9),(7,12),(0,2),(2,4)],[.inr ((5,9),(7,12),C8AdaptiveRow.word 0 12 7 6 5 9 8),.inr ((5,9),(0,2),C8AdaptiveRow.word 0 2 3 4 5 9 8),.inr ((5,9),(2,4),C8AdaptiveRow.word 0 1 2 4 5 9 8),.inl ((7,12),(0,2),C8RimCover.word 2 3 4 5 6 7 12 0),.inl ((7,12),(2,4),C8RimCover.word 4 5 6 7 12 0 1 2),.inr ((0,2),(2,4),C8AdaptiveRow.word 0 2 4 5 6 7 8)]),
  ([(0,9),(6,11),(1,3),(3,5)],[.inr ((0,9),(6,11),C8AdaptiveRow.word 0 9 8 7 6 11 10),.inr ((0,9),(1,3),C8AdaptiveRow.word 5 4 3 1 0 9 8),.inr ((0,9),(3,5),C8AdaptiveRow.word 5 3 2 1 0 9 8),.inl ((6,11),(1,3),C8RimCover.word 3 4 5 6 11 12 0 1),.inl ((6,11),(3,5),C8RimCover.word 5 6 11 12 0 1 2 3),.inr ((1,3),(3,5),C8AdaptiveRow.word 0 1 3 5 6 7 8)]),
  ([(1,10),(8,10),(0,4),(5,7)],[.inr ((1,10),(8,10),C8AdaptiveRow.word 0 1 10 8 7 6 5),.inl ((1,10),(0,4),C8RimCover.word 1 2 3 4 0 12 11 10),.inr ((1,10),(5,7),C8AdaptiveRow.word 0 1 10 9 8 7 5),.inr ((8,10),(0,4),C8AdaptiveRow.word 0 4 5 6 7 8 10),.inr ((8,10),(5,7),C8AdaptiveRow.word 0 12 11 10 8 7 5),.inr ((0,4),(5,7),C8AdaptiveRow.word 0 4 5 7 8 9 10)]),
  ([(4,8),(1,5),(10,12)],[.inl ((4,8),(1,5),C8RimCover.word 1 2 3 4 8 7 6 5),.inr ((4,8),(10,12),C8AdaptiveRow.word 0 12 10 9 8 4 5),.inr ((1,5),(10,12),C8AdaptiveRow.word 5 1 0 12 10 9 8)]),
  ([(0,11),(6,8)],[.inr ((0,11),(6,8),C8AdaptiveRow.word 0 11 10 9 8 6 5)]),
]⟩
private theorem check3 : C8AdaptiveRimCover.Checked p3 cover3 18 := by
  constructor <;> decide +kernel

private def cells : List (Cell sharedRows13 18) := [
  .unique ⟨p0,cover0,check0⟩,
  .unique ⟨p1,cover1,check1⟩,
  .unique ⟨p2,cover2,check2⟩,
  .unique ⟨p3,cover3,check3⟩,
]
private theorem allProfiles : C8FastRimProfiles.normalized 13 4=cells.map profile := by decide +kernel

theorem bound13At4 {n : Nat} (G : Graph n) (f : Fin 13 → Fin n) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast 14) (avoid : ¬ContainsExact G 8) (x : Fin n)
    (away : ∀ i,x≠f i) (hits : 4≤G.neighbourCountOn f x) : (G.induced f).edgeCount≤18 :=
  actual G f (by decide) once rim longest avoid x away (by decide) hits
    sharedRows13 sharedCheck13 cells (allProfiles ▸ List.Subset.refl _)

#print axioms bound13At4
end Erdos556External.C8MixedRimCover
