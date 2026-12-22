module
import all C8MixedRimCover
import all C8SharedRim14

/-! Christian Hissibini, private. Checked attachment certificate schedule. -/
namespace Erdos556External.C8MixedRimCover
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def cells : List (Cell sharedRows14 25) := [
  .shared ⟨[0,2,4,7,9,11],[⟨4,11,(0,2),2,true,false⟩,⟨4,9,(0,4),0,false,false⟩,⟨4,11,(2,4),0,false,false⟩,⟨4,9,(2,12),2,true,false⟩,⟨7,11,(5,8),2,true,true⟩,⟨4,11,(6,8),2,false,true⟩,⟨4,11,(9,11),5,false,false⟩,⟨4,11,(11,13),5,true,false⟩,⟨4,11,(0,12),4,true,false⟩,⟨0,11,(3,9),3,false,true⟩,⟨0,4,(1,12),2,true,true⟩,⟨7,11,(1,6),1,true,false⟩,⟨4,11,(1,13),3,true,false⟩,⟨4,9,(1,7),3,true,true⟩,⟨4,9,(3,5),1,true,true⟩,⟨4,7,(4,12),0,false,false⟩,⟨0,4,(3,6),3,false,false⟩,⟨0,4,(7,12),2,true,false⟩,⟨4,11,(7,9),3,false,true⟩,⟨4,11,(0,6),2,false,false⟩,⟨4,11,(1,3),1,true,false⟩,⟨2,7,(4,10),2,false,false⟩,⟨4,9,(0,8),4,true,true⟩,⟨4,11,(4,6),0,false,true⟩,⟨4,7,(3,11),1,true,false⟩,⟨4,11,(7,13),3,false,false⟩,⟨4,11,(5,7),1,false,true⟩,⟨4,9,(6,12),2,false,false⟩,⟨4,11,(1,9),3,true,true⟩,⟨4,11,(8,10),4,false,true⟩,⟨4,9,(5,13),1,false,false⟩,⟨4,7,(2,10),2,true,false⟩,⟨2,11,(10,12),4,true,true⟩,⟨4,7,(5,11),1,false,false⟩,⟨4,11,(2,8),2,true,true⟩,⟨7,11,(10,13),3,false,false⟩,⟨7,9,(3,8),4,true,true⟩,⟨7,11,(4,13),3,true,false⟩,⟨4,7,(6,10),2,false,false⟩,⟨4,11,(3,7),1,true,true⟩,⟨4,9,(9,13),5,true,false⟩,⟨4,9,(3,13),1,true,false⟩,⟨4,9,(7,11),3,false,false⟩,⟨2,11,(4,8),2,false,true⟩,⟨4,11,(0,10),4,true,true⟩,⟨4,11,(1,5),1,false,false⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,2,5,7,9,12],[⟨5,12,(0,2),3,true,false⟩,⟨7,12,(0,4),3,true,false⟩,⟨5,12,(2,4),1,true,false⟩,⟨7,12,(2,12),5,true,false⟩,⟨7,12,(6,8),1,true,true⟩,⟨5,9,(8,11),3,false,false⟩,⟨5,12,(9,11),4,false,true⟩,⟨7,12,(11,13),4,false,false⟩,⟨5,12,(0,12),5,true,false⟩,⟨9,12,(3,9),0,false,false⟩,⟨5,12,(1,13),4,true,false⟩,⟨9,12,(1,7),2,true,false⟩,⟨5,12,(3,5),0,false,false⟩,⟨9,12,(4,12),5,true,false⟩,⟨5,9,(3,6),2,true,true⟩,⟨5,9,(7,12),2,false,false⟩,⟨5,12,(7,9),2,false,true⟩,⟨9,12,(0,6),3,true,false⟩,⟨5,12,(1,3),2,true,false⟩,⟨7,12,(4,10),3,true,true⟩,⟨5,12,(0,8),3,false,false⟩,⟨2,12,(1,4),2,false,false⟩,⟨5,7,(6,11),1,false,false⟩,⟨5,9,(1,10),4,true,false⟩,⟨2,9,(4,6),2,false,true⟩,⟨7,12,(3,11),4,true,true⟩,⟨2,9,(7,13),3,true,true⟩,⟨5,12,(5,7),0,false,true⟩,⟨2,7,(6,12),4,true,true⟩,⟨7,12,(1,9),2,false,false⟩,⟨5,12,(8,10),3,false,true⟩,⟨9,12,(5,13),4,true,false⟩,⟨9,12,(2,10),1,false,false⟩,⟨5,12,(10,12),5,false,false⟩,⟨9,12,(5,11),4,true,true⟩,⟨9,12,(2,8),1,true,false⟩,⟨2,12,(10,13),3,true,true⟩,⟨7,9,(3,8),4,true,true⟩,⟨5,9,(4,13),1,true,false⟩,⟨9,12,(6,10),3,true,true⟩,⟨7,12,(3,7),0,false,false⟩,⟨5,12,(9,13),4,false,false⟩,⟨7,12,(3,13),4,true,false⟩,⟨2,7,(7,11),5,true,false⟩,⟨5,12,(4,8),1,true,true⟩,⟨7,12,(0,10),3,false,false⟩,⟨7,12,(1,5),2,true,false⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,3,5,7,10,12],[⟨5,12,(0,2),3,true,false⟩,⟨7,12,(0,4),3,true,false⟩,⟨5,12,(2,4),1,true,false⟩,⟨7,12,(2,12),5,true,false⟩,⟨0,10,(2,13),2,false,false⟩,⟨7,12,(6,8),1,true,true⟩,⟨0,10,(8,11),3,true,true⟩,⟨5,12,(9,11),4,false,true⟩,⟨7,12,(11,13),4,false,false⟩,⟨5,12,(0,12),5,true,false⟩,⟨7,10,(3,9),4,true,true⟩,⟨5,12,(1,13),4,true,false⟩,⟨7,10,(1,7),0,false,false⟩,⟨5,12,(3,5),0,false,false⟩,⟨7,10,(4,12),3,true,false⟩,⟨5,12,(7,9),2,false,true⟩,⟨7,10,(0,6),1,true,false⟩,⟨5,12,(1,3),2,true,false⟩,⟨7,12,(4,10),3,true,true⟩,⟨7,10,(0,8),1,false,false⟩,⟨3,7,(1,4),2,true,true⟩,⟨10,12,(6,11),4,true,true⟩,⟨3,7,(1,10),2,true,false⟩,⟨5,10,(4,6),1,true,true⟩,⟨7,12,(3,11),4,true,true⟩,⟨5,10,(7,13),2,false,false⟩,⟨5,12,(5,7),0,false,true⟩,⟨3,10,(6,12),3,false,false⟩,⟨7,12,(1,9),2,false,false⟩,⟨3,7,(6,9),3,false,false⟩,⟨10,12,(2,11),1,false,false⟩,⟨3,7,(0,5),3,true,true⟩,⟨5,12,(8,10),3,false,true⟩,⟨7,10,(5,13),2,true,false⟩,⟨7,10,(2,10),5,true,false⟩,⟨5,12,(10,12),5,false,false⟩,⟨0,7,(5,11),3,true,true⟩,⟨7,12,(2,8),1,false,false⟩,⟨3,12,(6,10),3,false,true⟩,⟨7,12,(3,7),0,false,false⟩,⟨7,10,(9,13),2,false,false⟩,⟨7,12,(3,13),4,true,false⟩,⟨3,12,(7,11),4,false,true⟩,⟨7,10,(4,8),3,true,true⟩,⟨7,12,(0,10),3,false,false⟩,⟨7,12,(1,5),2,true,false⟩],by constructor <;> decide +kernel⟩,
]
private theorem allProfiles : C8FastRimProfiles.normalized 14 6=cells.map profile := by decide +kernel

theorem bound14At6 {n : Nat} (G : Graph n) (f : Fin 14 → Fin n) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast 15) (avoid : ¬ContainsExact G 8) (x : Fin n)
    (away : ∀ i,x≠f i) (hits : 6≤G.neighbourCountOn f x) : (G.induced f).edgeCount≤25 :=
  actual G f (by decide) once rim longest avoid x away (by decide) hits
    sharedRows14 sharedCheck14 cells (allProfiles ▸ List.Subset.refl _)

#print axioms bound14At6
end Erdos556External.C8MixedRimCover
