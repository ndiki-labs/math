module
import all C8AnchorCells

/-! Christian Hissibini, private. Anchored rim certificates of length 14. -/
namespace Erdos556External.C8AnchorProfile
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def cells14 : List (Cell (rimDataForAnchor% Erdos556External.C8RimCover.rows14) 32) := [
  ⟨[0,2,4,7,9,11],[⟨4,11,(0,12),4,true,false⟩,⟨4,11,(1,3),1,true,false⟩,⟨4,11,(2,4),0,false,false⟩,⟨4,9,(3,5),1,true,true⟩,⟨0,4,(3,6),3,false,false⟩,⟨4,11,(5,7),1,false,true⟩,⟨7,11,(5,8),2,true,true⟩,⟨4,11,(6,8),2,false,true⟩,⟨7,11,(10,13),3,false,false⟩,⟨4,11,(11,13),5,true,false⟩,⟨4,11,(3,7),1,true,true⟩,⟨4,9,(7,11),3,false,false⟩,⟨4,9,(0,8),4,true,true⟩,⟨4,7,(5,11),1,false,false⟩,⟨4,11,(1,13),3,true,false⟩,⟨4,11,(2,8),2,true,true⟩,⟨4,9,(5,13),1,false,false⟩,⟨4,11,(7,9),3,false,true⟩,⟨0,11,(3,9),3,false,true⟩,⟨4,9,(6,12),2,false,false⟩,⟨4,11,(0,2),2,true,false⟩],by decide +kernel⟩,
  ⟨[0,2,5,7,9,12],[⟨5,12,(0,12),5,true,false⟩,⟨5,12,(1,3),2,true,false⟩,⟨5,12,(2,4),1,true,false⟩,⟨5,12,(3,5),0,false,false⟩,⟨5,9,(3,6),2,true,true⟩,⟨5,12,(5,7),0,false,true⟩,⟨7,12,(6,8),1,true,true⟩,⟨2,12,(10,13),3,true,true⟩,⟨7,12,(11,13),4,false,false⟩,⟨7,12,(3,7),0,false,false⟩,⟨2,7,(7,11),5,true,false⟩,⟨5,9,(7,12),2,false,false⟩,⟨2,12,(1,4),2,false,false⟩,⟨5,12,(0,8),3,false,false⟩,⟨9,12,(5,11),4,true,true⟩,⟨5,12,(1,13),4,true,false⟩,⟨9,12,(2,8),1,true,false⟩,⟨9,12,(5,13),4,true,false⟩,⟨5,12,(7,9),2,false,true⟩,⟨5,9,(2,11),3,true,false⟩,⟨5,9,(0,5),0,false,false⟩,⟨5,9,(8,11),3,false,false⟩],by decide +kernel⟩,
  ⟨[0,3,5,7,10,12],[⟨5,12,(0,12),5,true,false⟩,⟨5,12,(1,3),2,true,false⟩,⟨5,12,(2,4),1,true,false⟩,⟨5,12,(3,5),0,false,false⟩,⟨5,12,(5,7),0,false,true⟩,⟨7,12,(6,8),1,true,true⟩,⟨7,12,(11,13),4,false,false⟩,⟨7,12,(3,7),0,false,false⟩,⟨3,12,(7,11),4,false,true⟩,⟨3,7,(7,12),5,true,false⟩,⟨3,7,(1,4),2,true,true⟩,⟨7,10,(0,8),1,false,false⟩,⟨0,7,(5,11),3,true,true⟩,⟨5,12,(1,13),4,true,false⟩,⟨7,12,(2,8),1,false,false⟩,⟨7,10,(5,13),2,true,false⟩,⟨5,12,(7,9),2,false,true⟩,⟨10,12,(2,11),1,false,false⟩,⟨3,7,(0,5),3,true,true⟩,⟨0,10,(8,11),3,true,true⟩,⟨7,10,(3,9),4,true,true⟩,⟨3,10,(6,12),3,false,false⟩,⟨5,12,(0,2),3,true,false⟩,⟨7,12,(3,11),4,true,true⟩,⟨7,10,(0,6),1,true,false⟩,⟨5,12,(9,11),4,false,true⟩],by decide +kernel⟩,
]

private theorem covers14 : normalized 14 6 = cells14.map Cell.profile := by decide +kernel

private theorem checked14 : validate
    (rimDataForAnchor% Erdos556External.C8RimCover.rows14) 32 6 (Cells.erase cells14)=true :=
  cells_validate cells14 (covers14 ▸ List.Subset.refl _)

theorem bound14At6For26 {n : Nat} (G : Graph n) (f : Fin 14 → Fin n) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast 15) (avoid : ¬ContainsExact G 8) (x : Fin n)
    (away : ∀ i,x≠f i) (hits : 6≤G.neighbourCountOn f x) : (G.induced f).edgeCount≤32 :=
  certified G f (by decide) once rim longest avoid x away (by decide) hits
    (rimDataForAnchor% Erdos556External.C8RimCover.rows14)
    (rimDataForAnchor% Erdos556External.C8RimCover.check14) (Cells.erase cells14) checked14

#print axioms bound14At6For26
end Erdos556External.C8AnchorProfile
