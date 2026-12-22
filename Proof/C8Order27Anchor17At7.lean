module
import all C8AnchorCells
import all C8FastRimProfiles

/-! Christian Hissibini, private. Anchored rim certificates of length 17. -/
namespace Erdos556External.C8AnchorProfile
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def cells17 : List (Cell (rimDataForAnchor% Erdos556External.C8RimCover.rows17) 50) := [
  ⟨[0,2,4,7,9,12,14],[⟨4,14,(0,2),2,true,false⟩,⟨4,12,(6,15),2,false,false⟩,⟨4,12,(0,4),0,false,false⟩,⟨0,9,(3,7),3,false,true⟩,⟨0,9,(0,14),0,false,false⟩,⟨7,14,(4,16),3,true,false⟩,⟨4,14,(0,15),4,true,false⟩,⟨9,12,(10,16),1,false,false⟩,⟨4,14,(1,3),1,true,false⟩,⟨4,7,(1,9),3,true,false⟩,⟨4,14,(1,5),1,false,false⟩,⟨0,12,(3,14),3,false,false⟩,⟨0,4,(1,15),2,true,true⟩,⟨9,12,(6,14),3,true,false⟩,⟨4,14,(2,4),0,false,false⟩,⟨4,9,(0,8),4,true,true⟩,⟨7,14,(2,7),0,false,false⟩,⟨7,12,(9,15),2,false,false⟩,⟨4,9,(3,5),1,true,true⟩,⟨4,7,(2,10),2,true,false⟩,⟨0,4,(3,6),3,false,false⟩,⟨4,14,(5,10),1,false,true⟩,⟨4,12,(3,16),1,true,false⟩,⟨4,14,(0,13),4,true,true⟩,⟨2,9,(4,6),2,false,true⟩,⟨9,12,(4,12),5,true,false⟩,⟨4,12,(4,7),0,false,true⟩,⟨4,14,(6,11),2,false,true⟩,⟨0,9,(4,8),4,false,true⟩,⟨4,14,(0,6),2,false,false⟩,⟨2,9,(5,7),3,false,true⟩,⟨9,14,(5,13),4,true,true⟩],by decide +kernel⟩,
  ⟨[0,2,5,7,9,12,14],[⟨2,12,(0,2),0,false,false⟩,⟨2,14,(6,15),4,false,false⟩,⟨5,14,(0,3),2,true,false⟩,⟨12,14,(1,13),1,false,false⟩,⟨2,14,(0,4),2,false,false⟩,⟨0,9,(3,7),3,false,true⟩,⟨5,14,(0,14),5,true,false⟩,⟨7,14,(4,16),3,true,false⟩,⟨2,12,(0,15),2,true,false⟩,⟨9,12,(10,16),1,false,false⟩,⟨2,14,(1,3),1,false,false⟩,⟨2,5,(1,9),1,true,false⟩,⟨5,14,(1,4),1,true,false⟩,⟨7,9,(3,8),4,true,true⟩,⟨2,9,(1,5),1,true,true⟩,⟨0,12,(3,14),3,false,false⟩,⟨5,14,(1,15),4,true,false⟩,⟨9,12,(6,14),3,true,false⟩,⟨2,9,(2,4),0,false,true⟩,⟨2,5,(0,8),2,true,false⟩,⟨5,14,(2,5),0,false,false⟩,⟨9,12,(7,15),2,true,false⟩,⟨7,14,(2,7),0,false,false⟩,⟨7,12,(9,15),2,false,false⟩,⟨5,14,(2,16),3,true,false⟩,⟨9,12,(8,16),1,true,false⟩,⟨2,9,(3,5),1,false,true⟩,⟨5,12,(2,10),3,true,true⟩,⟨5,9,(3,6),2,true,true⟩,⟨2,12,(5,10),3,false,true⟩,⟨2,9,(4,6),2,false,true⟩,⟨9,12,(4,12),5,true,false⟩],by decide +kernel⟩,
  ⟨[0,2,5,7,10,12,14],[⟨2,12,(0,2),0,false,false⟩,⟨10,14,(6,15),4,true,false⟩,⟨5,14,(0,3),2,true,false⟩,⟨12,14,(1,13),1,false,false⟩,⟨2,14,(0,4),2,false,false⟩,⟨5,10,(3,7),2,true,true⟩,⟨5,14,(0,14),5,true,false⟩,⟨7,14,(4,16),3,true,false⟩,⟨2,12,(0,15),2,true,false⟩,⟨7,14,(10,16),3,false,false⟩,⟨2,14,(1,3),1,false,false⟩,⟨10,14,(1,9),1,true,false⟩,⟨5,14,(1,4),1,true,false⟩,⟨2,12,(3,8),1,false,true⟩,⟨5,14,(1,15),4,true,false⟩,⟨7,10,(6,14),1,true,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨10,14,(0,8),2,true,false⟩,⟨5,14,(2,5),0,false,false⟩,⟨7,10,(7,15),0,false,false⟩,⟨7,14,(2,7),0,false,false⟩,⟨7,12,(9,15),2,false,false⟩,⟨5,14,(2,16),3,true,false⟩,⟨7,12,(8,16),1,false,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨10,14,(2,10),0,false,false⟩,⟨2,10,(3,6),1,false,true⟩,⟨2,12,(5,10),3,false,true⟩,⟨2,12,(3,16),1,false,false⟩,⟨2,10,(0,13),2,true,false⟩,⟨5,10,(4,6),1,true,true⟩,⟨7,14,(4,12),3,true,true⟩],by decide +kernel⟩,
  ⟨[0,2,5,7,10,12,15],[⟨5,15,(0,2),3,true,false⟩,⟨2,7,(6,15),4,true,true⟩,⟨7,15,(0,4),3,true,false⟩,⟨7,15,(3,7),0,false,false⟩,⟨5,15,(0,15),5,true,false⟩,⟨2,12,(10,16),3,true,true⟩,⟨5,15,(1,3),2,true,false⟩,⟨7,15,(1,9),2,false,false⟩,⟨2,15,(1,4),2,false,false⟩,⟨2,12,(3,8),1,false,true⟩,⟨7,15,(1,5),2,true,false⟩,⟨7,15,(3,14),4,true,true⟩,⟨5,15,(2,4),1,true,false⟩,⟨5,15,(0,8),3,false,false⟩,⟨2,10,(2,5),0,false,true⟩,⟨12,15,(7,15),5,true,false⟩,⟨2,12,(2,7),0,false,true⟩,⟨7,12,(9,15),2,false,false⟩,⟨5,15,(3,5),0,false,false⟩,⟨7,10,(2,10),5,true,false⟩,⟨2,10,(3,6),1,false,true⟩,⟨5,15,(5,10),0,false,true⟩,⟨7,15,(3,16),4,true,false⟩,⟨10,15,(0,13),3,false,false⟩,⟨5,10,(4,6),1,true,true⟩,⟨7,10,(4,12),3,true,false⟩,⟨2,10,(4,7),2,false,true⟩,⟨10,12,(6,11),4,true,true⟩,⟨5,12,(5,7),0,false,true⟩,⟨7,10,(5,13),2,true,false⟩,⟨2,10,(5,8),3,false,true⟩,⟨5,7,(1,6),4,true,true⟩],by decide +kernel⟩,
  ⟨[0,3,5,7,10,12,15],[⟨5,15,(0,2),3,true,false⟩,⟨0,3,(6,15),2,true,false⟩,⟨3,12,(0,3),0,false,false⟩,⟨5,12,(1,13),4,true,false⟩,⟨7,15,(0,4),3,true,false⟩,⟨7,15,(3,7),0,false,false⟩,⟨3,12,(0,14),3,true,false⟩,⟨5,12,(4,16),1,true,false⟩,⟨5,15,(1,3),2,true,false⟩,⟨7,15,(1,9),2,false,false⟩,⟨3,7,(1,4),2,true,true⟩,⟨0,10,(3,8),3,false,true⟩,⟨7,15,(1,5),2,true,false⟩,⟨7,15,(3,14),4,true,true⟩,⟨3,12,(1,15),2,true,false⟩,⟨10,15,(6,14),4,true,true⟩,⟨5,15,(2,4),1,true,false⟩,⟨5,15,(0,8),3,false,false⟩,⟨0,10,(2,7),2,false,true⟩,⟨7,12,(9,15),2,false,false⟩,⟨3,12,(2,16),1,true,false⟩,⟨12,15,(8,16),4,true,false⟩,⟨5,15,(3,5),0,false,false⟩,⟨7,10,(2,10),5,true,false⟩,⟨7,15,(3,16),4,true,false⟩,⟨10,15,(0,13),3,false,false⟩,⟨5,10,(4,6),1,true,true⟩,⟨7,10,(4,12),3,true,false⟩,⟨7,10,(4,8),3,true,true⟩,⟨3,15,(0,6),3,false,false⟩,⟨5,12,(5,7),0,false,true⟩,⟨7,10,(5,13),2,true,false⟩],by decide +kernel⟩,
  ⟨[0,3,5,8,10,12,15],[⟨5,15,(0,2),3,true,false⟩,⟨8,12,(6,15),2,true,false⟩,⟨3,12,(0,3),0,false,false⟩,⟨5,12,(1,13),4,true,false⟩,⟨3,12,(0,14),3,true,false⟩,⟨8,15,(4,16),4,true,false⟩,⟨5,15,(1,3),2,true,false⟩,⟨5,10,(1,9),4,true,true⟩,⟨0,8,(1,4),1,false,true⟩,⟨8,15,(3,8),0,false,false⟩,⟨3,15,(1,5),2,false,false⟩,⟨0,12,(3,14),3,false,false⟩,⟨3,12,(1,15),2,true,false⟩,⟨10,15,(6,14),4,true,true⟩,⟨5,15,(2,4),1,true,false⟩,⟨8,12,(0,8),0,false,false⟩,⟨0,8,(2,5),2,false,true⟩,⟨12,15,(7,15),5,true,false⟩,⟨8,15,(2,7),1,true,false⟩,⟨0,12,(9,15),2,true,true⟩,⟨3,12,(2,16),1,true,false⟩,⟨12,15,(8,16),4,true,false⟩,⟨5,15,(3,5),0,false,false⟩,⟨5,12,(2,10),3,true,true⟩,⟨0,8,(3,6),3,false,true⟩,⟨8,12,(5,10),3,true,true⟩,⟨5,10,(4,6),1,true,true⟩,⟨5,8,(4,12),1,true,false⟩,⟨0,8,(4,7),4,false,true⟩,⟨10,12,(6,11),4,true,true⟩,⟨5,12,(4,8),1,true,true⟩,⟨3,15,(0,6),3,false,false⟩],by decide +kernel⟩,
  ⟨[0,3,5,8,10,13,15],[⟨5,15,(0,2),3,true,false⟩,⟨3,13,(6,15),3,false,false⟩,⟨0,8,(0,3),0,false,true⟩,⟨3,10,(1,13),2,true,false⟩,⟨5,13,(0,4),1,true,false⟩,⟨5,10,(3,7),2,true,true⟩,⟨5,15,(0,15),5,true,false⟩,⟨8,13,(10,16),2,false,false⟩,⟨5,15,(1,3),2,true,false⟩,⟨5,10,(1,9),4,true,true⟩,⟨0,8,(1,4),1,false,true⟩,⟨8,15,(3,8),0,false,false⟩,⟨5,13,(1,5),0,false,false⟩,⟨0,5,(3,14),3,true,true⟩,⟨5,15,(2,4),1,true,false⟩,⟨5,15,(0,8),3,false,false⟩,⟨0,8,(2,5),2,false,true⟩,⟨10,13,(7,15),3,true,false⟩,⟨0,13,(2,16),2,false,false⟩,⟨10,13,(8,16),2,true,false⟩,⟨5,15,(3,5),0,false,false⟩,⟨5,8,(2,10),3,true,false⟩,⟨0,8,(3,6),3,false,true⟩,⟨5,15,(5,10),0,false,true⟩,⟨5,13,(3,16),2,true,false⟩,⟨10,15,(0,13),3,false,false⟩,⟨5,10,(4,6),1,true,true⟩,⟨8,13,(4,12),4,true,true⟩,⟨0,8,(4,7),4,false,true⟩,⟨5,15,(6,11),1,false,true⟩,⟨3,10,(5,7),2,false,true⟩,⟨10,13,(5,13),5,true,false⟩],by decide +kernel⟩,
]

private theorem covers17 : C8FastRimProfiles.normalized 17 7 = cells17.map Cell.profile := by decide +kernel

private theorem checked17 : validate
    (rimDataForAnchor% Erdos556External.C8RimCover.rows17) 50 7 (Cells.erase cells17)=true :=
  cells_validate cells17 (by
    intro a ha
    rw [←covers17]
    exact C8FastRimProfiles.covers 17 7 ha)

theorem bound17At7For27 {n : Nat} (G : Graph n) (f : Fin 17 → Fin n) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast 18) (avoid : ¬ContainsExact G 8) (x : Fin n)
    (away : ∀ i,x≠f i) (hits : 7≤G.neighbourCountOn f x) : (G.induced f).edgeCount≤50 :=
  certified G f (by decide) once rim longest avoid x away (by decide) hits
    (rimDataForAnchor% Erdos556External.C8RimCover.rows17)
    (rimDataForAnchor% Erdos556External.C8RimCover.check17) (Cells.erase cells17) checked17

#print axioms bound17At7For27
end Erdos556External.C8AnchorProfile
