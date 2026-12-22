module
import all C8AnchorCells

/-! Christian Hissibini, private. Anchored rim certificates of length 17. -/
namespace Erdos556External.C8AnchorProfile
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def cells17 : List (Cell (rimDataForAnchor% Erdos556External.C8RimCover.rows17) 65) := [
  ⟨[0,2,4,7],[⟨0,7,(0,2),0,false,true⟩,⟨2,7,(6,15),4,true,true⟩],by decide +kernel⟩,
  ⟨[0,2,4,9],[⟨0,9,(0,4),0,false,true⟩,⟨0,9,(3,7),3,false,true⟩],by decide +kernel⟩,
  ⟨[0,2,4,12],[⟨2,12,(0,2),0,false,false⟩,⟨4,12,(6,15),2,false,false⟩],by decide +kernel⟩,
  ⟨[0,2,4,14],[⟨4,14,(0,2),2,true,false⟩,⟨2,14,(6,15),4,false,false⟩],by decide +kernel⟩,
  ⟨[0,2,5,7],[⟨0,7,(0,2),0,false,true⟩,⟨2,7,(6,15),4,true,true⟩],by decide +kernel⟩,
  ⟨[0,2,5,9],[⟨0,9,(0,4),0,false,true⟩,⟨0,9,(3,7),3,false,true⟩],by decide +kernel⟩,
  ⟨[0,2,5,10],[⟨2,10,(2,5),0,false,true⟩,⟨0,10,(7,15),2,true,true⟩],by decide +kernel⟩,
  ⟨[0,2,5,12],[⟨2,12,(0,2),0,false,false⟩,⟨2,5,(6,15),4,true,false⟩],by decide +kernel⟩,
  ⟨[0,2,5,14],[⟨5,14,(0,3),2,true,false⟩,⟨5,14,(1,13),4,true,true⟩],by decide +kernel⟩,
  ⟨[0,2,5,15],[⟨5,15,(0,2),3,true,false⟩,⟨2,5,(6,15),4,true,false⟩],by decide +kernel⟩,
  ⟨[0,2,7,9],[⟨0,7,(0,2),0,false,true⟩,⟨2,7,(6,15),4,true,true⟩],by decide +kernel⟩,
  ⟨[0,2,7,10],[⟨0,7,(0,2),0,false,true⟩,⟨2,7,(6,15),4,true,true⟩],by decide +kernel⟩,
  ⟨[0,2,7,12],[⟨2,12,(0,2),0,false,false⟩,⟨2,7,(6,15),4,true,true⟩],by decide +kernel⟩,
  ⟨[0,2,7,14],[⟨0,7,(0,2),0,false,true⟩,⟨2,14,(6,15),4,false,false⟩],by decide +kernel⟩,
  ⟨[0,2,7,15],[⟨0,7,(0,2),0,false,true⟩,⟨2,7,(6,15),4,true,true⟩],by decide +kernel⟩,
  ⟨[0,2,9,12],[⟨2,12,(0,2),0,false,false⟩,⟨0,9,(6,15),2,true,true⟩],by decide +kernel⟩,
  ⟨[0,2,9,14],[⟨2,14,(0,4),2,false,false⟩,⟨0,9,(3,7),3,false,true⟩],by decide +kernel⟩,
  ⟨[0,2,10,12],[⟨2,12,(0,15),2,true,false⟩,⟨2,12,(10,16),3,true,true⟩],by decide +kernel⟩,
  ⟨[0,2,10,14],[⟨0,10,(0,15),0,false,false⟩,⟨0,14,(10,16),1,true,true⟩],by decide +kernel⟩,
  ⟨[0,2,10,15],[⟨2,15,(1,4),2,false,false⟩,⟨0,10,(3,8),3,false,true⟩],by decide +kernel⟩,
  ⟨[0,2,12,14],[⟨2,12,(0,2),0,false,false⟩,⟨2,14,(6,15),4,false,false⟩],by decide +kernel⟩,
  ⟨[0,2,12,15],[⟨2,12,(0,15),2,true,false⟩,⟨2,12,(10,16),3,true,true⟩],by decide +kernel⟩,
  ⟨[0,3,5,7],[⟨0,7,(0,2),0,false,true⟩,⟨0,3,(6,15),2,true,false⟩],by decide +kernel⟩,
  ⟨[0,3,5,8],[⟨3,8,(1,5),2,true,true⟩,⟨0,5,(3,14),3,true,true⟩],by decide +kernel⟩,
  ⟨[0,3,5,10],[⟨3,10,(5,7),2,false,true⟩,⟨3,10,(5,13),2,false,false⟩],by decide +kernel⟩,
  ⟨[0,3,5,12],[⟨3,12,(0,3),0,false,false⟩,⟨5,12,(1,13),4,true,false⟩],by decide +kernel⟩,
  ⟨[0,3,5,13],[⟨3,13,(0,2),1,true,false⟩,⟨3,13,(6,15),3,false,false⟩],by decide +kernel⟩,
  ⟨[0,3,5,15],[⟨5,15,(0,2),3,true,false⟩,⟨0,3,(6,15),2,true,false⟩],by decide +kernel⟩,
  ⟨[0,3,7,10],[⟨0,7,(0,2),0,false,true⟩,⟨0,3,(6,15),2,true,false⟩],by decide +kernel⟩,
  ⟨[0,3,7,12],[⟨0,7,(0,2),0,false,true⟩,⟨0,3,(6,15),2,true,false⟩],by decide +kernel⟩,
  ⟨[0,3,7,15],[⟨0,7,(0,2),0,false,true⟩,⟨0,3,(6,15),2,true,false⟩],by decide +kernel⟩,
  ⟨[0,3,8,10],[⟨0,8,(0,3),0,false,true⟩,⟨3,10,(1,13),2,true,false⟩],by decide +kernel⟩,
  ⟨[0,3,8,12],[⟨3,12,(0,14),3,true,false⟩,⟨3,12,(4,16),1,false,false⟩],by decide +kernel⟩,
  ⟨[0,3,8,13],[⟨3,13,(0,2),1,true,false⟩,⟨3,13,(6,15),3,false,false⟩],by decide +kernel⟩,
  ⟨[0,3,8,15],[⟨0,8,(1,4),1,false,true⟩,⟨8,15,(3,8),0,false,false⟩],by decide +kernel⟩,
  ⟨[0,3,10,12],[⟨3,12,(0,3),0,false,false⟩,⟨3,10,(1,13),2,true,false⟩],by decide +kernel⟩,
  ⟨[0,3,10,13],[⟨3,13,(0,2),1,true,false⟩,⟨3,13,(6,15),3,false,false⟩],by decide +kernel⟩,
  ⟨[0,3,10,15],[⟨3,15,(2,4),1,false,false⟩,⟨3,10,(0,8),3,true,true⟩],by decide +kernel⟩,
  ⟨[0,3,12,15],[⟨3,12,(0,14),3,true,false⟩,⟨3,12,(4,16),1,false,false⟩],by decide +kernel⟩,
  ⟨[0,3,13,15],[⟨3,13,(0,2),1,true,false⟩,⟨3,13,(6,15),3,false,false⟩],by decide +kernel⟩,
  ⟨[0,4,7,9],[⟨0,7,(0,2),0,false,true⟩,⟨0,9,(6,15),2,true,true⟩],by decide +kernel⟩,
  ⟨[0,4,7,12],[⟨0,7,(0,2),0,false,true⟩,⟨4,12,(6,15),2,false,false⟩],by decide +kernel⟩,
  ⟨[0,4,7,14],[⟨4,14,(0,15),4,true,false⟩,⟨7,14,(10,16),3,false,false⟩],by decide +kernel⟩,
  ⟨[0,4,8,12],[⟨0,8,(1,4),1,false,true⟩,⟨4,12,(3,8),1,true,true⟩],by decide +kernel⟩,
  ⟨[0,4,8,13],[⟨4,13,(0,14),4,true,false⟩,⟨0,8,(4,16),1,true,true⟩],by decide +kernel⟩,
  ⟨[0,4,9,12],[⟨4,12,(0,4),0,false,false⟩,⟨0,9,(3,7),3,false,true⟩],by decide +kernel⟩,
  ⟨[0,4,9,13],[⟨4,13,(0,3),1,true,false⟩,⟨0,9,(1,13),1,false,false⟩],by decide +kernel⟩,
  ⟨[0,4,9,14],[⟨4,14,(0,2),2,true,false⟩,⟨0,9,(6,15),2,true,true⟩],by decide +kernel⟩,
  ⟨[0,4,12,14],[⟨4,14,(0,2),2,true,false⟩,⟨4,12,(6,15),2,false,false⟩],by decide +kernel⟩,
  ⟨[0,5,7,9],[⟨0,7,(0,2),0,false,true⟩,⟨0,9,(6,15),2,true,true⟩],by decide +kernel⟩,
  ⟨[0,5,7,10],[⟨0,7,(1,3),1,false,true⟩,⟨5,10,(1,9),4,true,true⟩],by decide +kernel⟩,
  ⟨[0,5,7,12],[⟨0,7,(1,3),1,false,true⟩,⟨0,5,(1,9),1,false,false⟩],by decide +kernel⟩,
  ⟨[0,5,7,14],[⟨5,14,(0,3),2,true,false⟩,⟨5,14,(1,13),4,true,true⟩],by decide +kernel⟩,
  ⟨[0,5,7,15],[⟨7,15,(0,4),3,true,false⟩,⟨7,15,(3,7),0,false,false⟩],by decide +kernel⟩,
  ⟨[0,5,8,10],[⟨0,8,(1,4),1,false,true⟩,⟨0,10,(3,8),3,false,true⟩],by decide +kernel⟩,
  ⟨[0,5,8,12],[⟨0,8,(0,3),0,false,true⟩,⟨5,12,(1,13),4,true,false⟩],by decide +kernel⟩,
  ⟨[0,5,8,13],[⟨5,13,(0,4),1,true,false⟩,⟨0,5,(3,7),3,false,false⟩],by decide +kernel⟩,
  ⟨[0,5,8,15],[⟨5,15,(1,3),2,true,false⟩,⟨5,8,(1,9),4,true,false⟩],by decide +kernel⟩,
  ⟨[0,5,9,12],[⟨0,9,(0,4),0,false,true⟩,⟨0,9,(3,7),3,false,true⟩],by decide +kernel⟩,
  ⟨[0,5,9,13],[⟨5,13,(0,4),1,true,false⟩,⟨0,9,(3,7),3,false,true⟩],by decide +kernel⟩,
  ⟨[0,5,9,14],[⟨5,14,(0,3),2,true,false⟩,⟨5,14,(1,13),4,true,true⟩],by decide +kernel⟩,
  ⟨[0,5,10,12],[⟨0,10,(2,7),2,false,true⟩,⟨0,12,(9,15),2,true,true⟩],by decide +kernel⟩,
  ⟨[0,5,10,13],[⟨5,13,(0,4),1,true,false⟩,⟨5,10,(3,7),2,true,true⟩],by decide +kernel⟩,
  ⟨[0,5,10,14],[⟨5,14,(0,3),2,true,false⟩,⟨5,14,(1,13),4,true,true⟩],by decide +kernel⟩,
  ⟨[0,5,10,15],[⟨5,15,(1,3),2,true,false⟩,⟨5,10,(1,9),4,true,true⟩],by decide +kernel⟩,
  ⟨[0,5,12,14],[⟨5,14,(0,3),2,true,false⟩,⟨12,14,(1,13),1,false,false⟩],by decide +kernel⟩,
  ⟨[0,5,12,15],[⟨5,15,(1,3),2,true,false⟩,⟨0,5,(1,9),1,false,false⟩],by decide +kernel⟩,
  ⟨[0,5,13,15],[⟨5,13,(0,4),1,true,false⟩,⟨0,5,(3,7),3,false,false⟩],by decide +kernel⟩,
  ⟨[0,7,9,12],[⟨0,7,(0,2),0,false,true⟩,⟨0,9,(6,15),2,true,true⟩],by decide +kernel⟩,
  ⟨[0,7,9,14],[⟨0,7,(0,2),0,false,true⟩,⟨0,9,(6,15),2,true,true⟩],by decide +kernel⟩,
  ⟨[0,7,10,12],[⟨0,10,(2,7),2,false,true⟩,⟨7,12,(9,15),2,false,false⟩],by decide +kernel⟩,
  ⟨[0,7,10,14],[⟨0,7,(0,2),0,false,true⟩,⟨10,14,(6,15),4,true,false⟩],by decide +kernel⟩,
  ⟨[0,7,10,15],[⟨7,15,(0,4),3,true,false⟩,⟨7,15,(3,7),0,false,false⟩],by decide +kernel⟩,
  ⟨[0,7,12,14],[⟨7,14,(2,7),0,false,false⟩,⟨7,12,(9,15),2,false,false⟩],by decide +kernel⟩,
  ⟨[0,7,12,15],[⟨7,15,(0,4),3,true,false⟩,⟨7,15,(3,7),0,false,false⟩],by decide +kernel⟩,
  ⟨[0,8,10,12],[⟨0,8,(1,4),1,false,true⟩,⟨0,10,(3,8),3,false,true⟩],by decide +kernel⟩,
  ⟨[0,8,10,13],[⟨0,10,(0,15),0,false,false⟩,⟨8,13,(10,16),2,false,false⟩],by decide +kernel⟩,
  ⟨[0,8,10,15],[⟨0,8,(1,4),1,false,true⟩,⟨8,15,(3,8),0,false,false⟩],by decide +kernel⟩,
  ⟨[0,8,12,15],[⟨0,8,(1,4),1,false,true⟩,⟨8,15,(3,8),0,false,false⟩],by decide +kernel⟩,
  ⟨[0,8,13,15],[⟨0,8,(1,4),1,false,true⟩,⟨8,15,(3,8),0,false,false⟩],by decide +kernel⟩,
  ⟨[0,9,12,14],[⟨0,9,(0,4),0,false,true⟩,⟨0,9,(3,7),3,false,true⟩],by decide +kernel⟩,
  ⟨[0,10,12,14],[⟨0,10,(0,15),0,false,false⟩,⟨0,14,(10,16),1,true,true⟩],by decide +kernel⟩,
  ⟨[0,10,12,15],[⟨0,10,(2,7),2,false,true⟩,⟨0,12,(9,15),2,true,true⟩],by decide +kernel⟩,
  ⟨[0,10,13,15],[⟨0,13,(2,16),2,false,false⟩,⟨10,13,(8,16),2,true,false⟩],by decide +kernel⟩,
]

private theorem covers17 : normalized 17 4 = cells17.map Cell.profile := by decide +kernel

private theorem checked17 : validate
    (rimDataForAnchor% Erdos556External.C8RimCover.rows17) 65 4 (Cells.erase cells17)=true :=
  cells_validate cells17 (covers17 ▸ List.Subset.refl _)

theorem bound17At4 {n : Nat} (G : Graph n) (f : Fin 17 → Fin n) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast 18) (avoid : ¬ContainsExact G 8) (x : Fin n)
    (away : ∀ i,x≠f i) (hits : 4≤G.neighbourCountOn f x) : (G.induced f).edgeCount≤65 :=
  certified G f (by decide) once rim longest avoid x away (by decide) hits
    (rimDataForAnchor% Erdos556External.C8RimCover.rows17)
    (rimDataForAnchor% Erdos556External.C8RimCover.check17) (Cells.erase cells17) checked17

#print axioms bound17At4
end Erdos556External.C8AnchorProfile
