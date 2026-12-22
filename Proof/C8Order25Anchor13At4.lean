module
import all C8AnchorCells

/-! Christian Hissibini, private. Anchored rim certificates of length 13. -/
namespace Erdos556External.C8AnchorProfile
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def cells13 : List (Cell (rimDataForAnchor% Erdos556External.C8RimCover.rows13) 29) := [
  ⟨[0,2,5,10],[⟨5,10,(2,5),0,false,false⟩,⟨5,10,(2,12),3,true,false⟩,⟨2,10,(3,6),1,false,true⟩,⟨2,10,(6,9),4,false,true⟩,⟨0,5,(8,11),2,true,false⟩,⟨0,5,(9,12),1,true,false⟩,⟨5,10,(1,9),4,true,true⟩,⟨5,10,(4,6),1,true,true⟩,⟨0,10,(4,9),4,false,true⟩,⟨2,5,(7,12),3,true,false⟩,⟨2,10,(1,3),1,false,false⟩,⟨2,10,(6,11),4,false,false⟩,⟨0,10,(3,8),3,false,true⟩,⟨0,5,(1,12),1,true,true⟩,⟨0,10,(7,11),2,true,true⟩,⟨2,5,(4,8),2,false,false⟩,⟨5,10,(1,11),4,true,false⟩],by decide +kernel⟩,
  ⟨[0,3,5,8],[⟨0,8,(2,5),2,false,true⟩,⟨3,8,(2,12),1,true,false⟩,⟨0,8,(3,6),3,false,true⟩,⟨0,5,(6,9),4,true,false⟩,⟨3,8,(8,11),5,true,false⟩,⟨3,8,(9,12),4,true,false⟩,⟨5,8,(1,9),4,true,false⟩,⟨0,5,(4,6),4,false,false⟩,⟨5,8,(0,8),5,true,false⟩,⟨0,3,(5,10),3,true,false⟩,⟨3,8,(2,4),1,true,true⟩,⟨5,8,(2,10),3,true,false⟩,⟨5,8,(0,5),0,false,false⟩,⟨3,8,(7,9),4,false,false⟩,⟨0,8,(2,11),2,false,false⟩,⟨3,8,(1,5),2,true,true⟩,⟨0,8,(5,8),5,false,false⟩],by decide +kernel⟩,
  ⟨[0,3,8,11],[⟨0,8,(2,5),2,false,true⟩,⟨3,8,(2,12),1,true,false⟩,⟨3,11,(3,6),0,false,true⟩,⟨3,11,(6,9),3,false,true⟩,⟨3,11,(8,11),5,false,false⟩,⟨3,8,(9,12),4,true,false⟩,⟨3,11,(10,12),4,true,true⟩,⟨3,11,(0,9),3,true,true⟩,⟨3,8,(0,3),0,false,false⟩,⟨0,3,(0,8),0,false,false⟩,⟨0,3,(5,10),3,true,false⟩,⟨3,11,(2,4),1,false,false⟩,⟨0,8,(2,11),2,false,false⟩,⟨3,11,(1,5),2,false,false⟩,⟨3,11,(5,8),2,false,true⟩],by decide +kernel⟩,
  ⟨[0,5,8,10],[⟨5,10,(2,5),0,false,false⟩,⟨5,10,(2,12),3,true,false⟩,⟨0,8,(3,6),3,false,true⟩,⟨0,5,(6,9),4,true,false⟩,⟨0,5,(8,11),2,true,false⟩,⟨0,5,(9,12),1,true,false⟩,⟨8,10,(1,9),1,false,false⟩,⟨5,10,(4,6),1,true,true⟩,⟨5,8,(2,10),3,true,false⟩,⟨5,8,(0,5),0,false,false⟩,⟨0,8,(7,9),4,true,true⟩,⟨0,10,(3,12),3,false,false⟩,⟨5,8,(2,6),3,true,true⟩,⟨0,5,(7,10),3,true,false⟩,⟨5,8,(4,12),1,true,false⟩,⟨0,10,(2,7),2,false,true⟩,⟨5,10,(9,11),4,false,false⟩],by decide +kernel⟩,
]

private theorem covers13 : normalized 13 4 = cells13.map Cell.profile := by decide +kernel

private theorem checked13 : validate
    (rimDataForAnchor% Erdos556External.C8RimCover.rows13) 29 4 (Cells.erase cells13)=true :=
  cells_validate cells13 (covers13 ▸ List.Subset.refl _)

theorem bound13At4 {n : Nat} (G : Graph n) (f : Fin 13 → Fin n) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast 14) (avoid : ¬ContainsExact G 8) (x : Fin n)
    (away : ∀ i,x≠f i) (hits : 4≤G.neighbourCountOn f x) : (G.induced f).edgeCount≤29 :=
  certified G f (by decide) once rim longest avoid x away (by decide) hits
    (rimDataForAnchor% Erdos556External.C8RimCover.rows13)
    (rimDataForAnchor% Erdos556External.C8RimCover.check13) (Cells.erase cells13) checked13

#print axioms bound13At4
end Erdos556External.C8AnchorProfile
