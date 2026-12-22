module
import all C8AnchorCells

/-! Christian Hissibini, private. Anchored rim certificates of length 16. -/
namespace Erdos556External.C8AnchorProfile
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def cells16 : List (Cell (rimDataForAnchor% Erdos556External.C8RimCover.rows16) 53) := [
  ⟨[0,2,4,7,9],[⟨2,9,(2,4),0,false,true⟩,⟨0,7,(3,9),3,false,false⟩,⟨4,9,(2,6),2,true,true⟩,⟨0,7,(3,15),1,true,true⟩,⟨2,9,(2,14),0,false,false⟩,⟨2,9,(11,15),3,true,false⟩],by decide +kernel⟩,
  ⟨[0,2,4,7,11],[⟨2,11,(1,15),1,true,false⟩,⟨4,11,(0,10),4,true,true⟩,⟨0,7,(2,4),2,false,true⟩,⟨0,11,(3,9),3,false,true⟩,⟨2,11,(2,6),0,false,true⟩,⟨4,11,(3,15),1,true,false⟩],by decide +kernel⟩,
  ⟨[0,2,4,9,11],[⟨0,4,(1,14),2,true,true⟩,⟨9,11,(10,15),1,false,false⟩,⟨2,11,(1,15),1,true,false⟩,⟨4,11,(0,10),4,true,true⟩,⟨2,9,(2,4),0,false,true⟩,⟨0,11,(3,9),3,false,true⟩],by decide +kernel⟩,
  ⟨[0,2,4,9,13],[⟨4,13,(1,15),3,true,false⟩,⟨4,9,(0,10),4,true,false⟩,⟨4,13,(2,4),0,false,false⟩,⟨4,13,(3,9),1,true,true⟩,⟨4,9,(2,6),2,true,true⟩,⟨0,13,(3,15),3,false,false⟩],by decide +kernel⟩,
  ⟨[0,2,4,11,13],[⟨4,13,(1,15),3,true,false⟩,⟨4,11,(0,10),4,true,true⟩,⟨4,13,(2,4),0,false,false⟩,⟨4,13,(3,9),1,true,true⟩,⟨2,11,(2,6),0,false,true⟩,⟨4,11,(3,15),1,true,false⟩],by decide +kernel⟩,
  ⟨[0,2,5,7,9],[⟨5,9,(8,11),3,false,false⟩,⟨0,5,(1,15),1,true,true⟩,⟨2,7,(0,10),2,true,false⟩,⟨2,9,(2,4),0,false,true⟩,⟨2,5,(3,9),1,false,false⟩],by decide +kernel⟩,
  ⟨[0,2,5,7,14],[⟨5,14,(1,15),4,true,false⟩,⟨7,14,(0,10),3,false,false⟩,⟨5,14,(2,4),1,true,false⟩,⟨2,5,(3,9),1,false,false⟩,⟨7,14,(2,6),1,true,false⟩,⟨7,14,(3,15),4,true,false⟩],by decide +kernel⟩,
  ⟨[0,2,5,9,13],[⟨5,13,(2,15),3,true,false⟩,⟨5,13,(8,11),3,false,true⟩,⟨5,13,(0,3),2,true,false⟩,⟨5,13,(1,12),4,true,true⟩],by decide +kernel⟩,
  ⟨[0,2,5,9,14],[⟨5,9,(8,11),3,false,false⟩,⟨5,14,(1,15),4,true,false⟩,⟨0,5,(0,10),0,false,false⟩,⟨5,14,(2,4),1,true,false⟩,⟨9,14,(3,9),0,false,false⟩],by decide +kernel⟩,
  ⟨[0,2,7,9,11],[⟨2,11,(1,15),1,true,false⟩,⟨2,7,(0,10),2,true,false⟩,⟨2,9,(2,4),0,false,true⟩,⟨0,11,(3,9),3,false,true⟩,⟨2,11,(2,6),0,false,true⟩,⟨2,11,(3,15),1,false,false⟩],by decide +kernel⟩,
  ⟨[0,2,7,9,14],[⟨2,9,(2,4),0,false,true⟩,⟨9,14,(3,9),0,false,false⟩,⟨7,14,(2,6),1,true,false⟩,⟨7,14,(3,15),4,true,false⟩,⟨7,14,(2,14),5,true,false⟩,⟨7,14,(11,15),4,false,false⟩],by decide +kernel⟩,
  ⟨[0,2,7,11,14],[⟨2,11,(1,15),1,true,false⟩,⟨7,14,(0,10),3,false,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨0,11,(3,9),3,false,true⟩,⟨7,14,(2,6),1,true,false⟩,⟨7,14,(3,15),4,true,false⟩],by decide +kernel⟩,
  ⟨[0,2,9,11,13],[⟨2,11,(1,15),1,true,false⟩,⟨2,13,(0,10),2,true,true⟩,⟨2,9,(2,4),0,false,true⟩,⟨2,13,(3,9),1,false,true⟩,⟨2,11,(2,6),0,false,true⟩,⟨2,11,(3,15),1,false,false⟩],by decide +kernel⟩,
  ⟨[0,2,9,11,14],[⟨2,9,(2,4),0,false,true⟩,⟨9,14,(3,9),0,false,false⟩,⟨2,11,(2,6),0,false,true⟩,⟨2,11,(3,15),1,false,false⟩,⟨2,9,(2,14),0,false,false⟩,⟨2,9,(11,15),3,true,false⟩],by decide +kernel⟩,
  ⟨[0,3,5,7,12],[⟨0,12,(2,15),2,false,false⟩,⟨3,12,(1,15),2,true,false⟩,⟨3,12,(0,10),3,true,true⟩,⟨0,7,(2,4),2,false,true⟩,⟨5,12,(3,9),2,true,true⟩],by decide +kernel⟩,
  ⟨[0,3,5,7,14],[⟨5,14,(1,15),4,true,false⟩,⟨7,14,(0,10),3,false,false⟩,⟨5,14,(2,4),1,true,false⟩,⟨3,14,(3,9),0,false,true⟩,⟨7,14,(2,6),1,true,false⟩,⟨7,14,(3,15),4,true,false⟩],by decide +kernel⟩,
  ⟨[0,3,5,8,12],[⟨0,12,(2,15),2,false,false⟩,⟨0,8,(8,11),5,true,false⟩,⟨0,8,(0,3),0,false,true⟩,⟨0,8,(1,12),1,false,false⟩],by decide +kernel⟩,
  ⟨[0,3,5,12,14],[⟨0,12,(2,15),2,false,false⟩,⟨5,14,(1,15),4,true,false⟩,⟨3,12,(0,10),3,true,true⟩,⟨5,14,(2,4),1,true,false⟩,⟨5,12,(3,9),2,true,true⟩],by decide +kernel⟩,
  ⟨[0,3,7,11,14],[⟨3,11,(2,15),1,true,false⟩,⟨3,11,(8,11),5,false,false⟩,⟨3,11,(1,14),2,true,false⟩,⟨3,11,(10,15),4,true,true⟩],by decide +kernel⟩,
  ⟨[0,3,7,12,14],[⟨0,12,(2,15),2,false,false⟩,⟨3,7,(1,4),2,true,true⟩,⟨12,14,(2,13),1,false,false⟩,⟨3,12,(1,15),2,true,false⟩,⟨7,14,(0,10),3,false,false⟩],by decide +kernel⟩,
  ⟨[0,4,7,9,11],[⟨0,4,(1,14),2,true,true⟩,⟨9,11,(10,15),1,false,false⟩,⟨0,11,(1,15),1,false,false⟩,⟨4,11,(0,10),4,true,true⟩,⟨0,7,(2,4),2,false,true⟩,⟨0,11,(3,9),3,false,true⟩],by decide +kernel⟩,
  ⟨[0,4,7,9,12],[⟨4,12,(2,15),2,true,false⟩,⟨4,12,(8,11),4,false,true⟩,⟨4,12,(1,4),0,false,false⟩,⟨0,4,(2,13),3,true,true⟩],by decide +kernel⟩,
  ⟨[0,4,8,11,13],[⟨0,8,(8,11),5,true,false⟩,⟨0,8,(0,3),0,false,true⟩,⟨11,13,(1,12),1,false,false⟩,⟨0,8,(1,4),1,false,true⟩,⟨0,4,(2,13),3,true,true⟩],by decide +kernel⟩,
  ⟨[0,4,9,11,13],[⟨0,4,(1,14),2,true,true⟩,⟨9,11,(10,15),1,false,false⟩,⟨4,13,(1,15),3,true,false⟩,⟨4,11,(0,10),4,true,true⟩,⟨4,13,(2,4),0,false,false⟩,⟨4,13,(3,9),1,true,true⟩],by decide +kernel⟩,
  ⟨[0,5,7,9,12],[⟨0,12,(2,15),2,false,false⟩,⟨5,9,(8,11),3,false,false⟩,⟨0,5,(1,15),1,true,true⟩,⟨9,12,(0,10),1,false,false⟩],by decide +kernel⟩,
  ⟨[0,5,7,9,14],[⟨5,9,(8,11),3,false,false⟩,⟨5,14,(1,15),4,true,false⟩,⟨7,14,(0,10),3,false,false⟩,⟨5,14,(2,4),1,true,false⟩,⟨9,14,(3,9),0,false,false⟩],by decide +kernel⟩,
  ⟨[0,5,7,12,14],[⟨0,12,(2,15),2,false,false⟩,⟨5,14,(1,15),4,true,false⟩,⟨7,14,(0,10),3,false,false⟩,⟨5,14,(2,4),1,true,false⟩,⟨5,12,(3,9),2,true,true⟩],by decide +kernel⟩,
  ⟨[0,5,9,12,14],[⟨0,12,(2,15),2,false,false⟩,⟨5,9,(8,11),3,false,false⟩,⟨5,14,(1,15),4,true,false⟩,⟨9,12,(0,10),1,false,false⟩],by decide +kernel⟩,
  ⟨[0,7,9,11,14],[⟨0,11,(1,15),1,false,false⟩,⟨7,14,(0,10),3,false,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨9,14,(3,9),0,false,false⟩,⟨7,14,(2,6),1,true,false⟩,⟨7,14,(3,15),4,true,false⟩],by decide +kernel⟩,
  ⟨[0,7,9,12,14],[⟨0,12,(2,15),2,false,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨9,14,(3,9),0,false,false⟩,⟨7,14,(2,6),1,true,false⟩,⟨7,14,(3,15),4,true,false⟩],by decide +kernel⟩,
]

private theorem covers16 : normalized 16 5 = cells16.map Cell.profile := by decide +kernel

private theorem checked16 : validate
    (rimDataForAnchor% Erdos556External.C8RimCover.rows16) 53 5 (Cells.erase cells16)=true :=
  cells_validate cells16 (covers16 ▸ List.Subset.refl _)

theorem bound16 {n : Nat} (G : Graph n) (f : Fin 16 → Fin n) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast 17) (avoid : ¬ContainsExact G 8) (x : Fin n)
    (away : ∀ i,x≠f i) (hits : 5≤G.neighbourCountOn f x) : (G.induced f).edgeCount≤53 :=
  certified G f (by decide) once rim longest avoid x away (by decide) hits
    (rimDataForAnchor% Erdos556External.C8RimCover.rows16)
    (rimDataForAnchor% Erdos556External.C8RimCover.check16) (Cells.erase cells16) checked16

#print axioms bound16
end Erdos556External.C8AnchorProfile
