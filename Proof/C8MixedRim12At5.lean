module
import all C8MixedRimCover
import all C8SharedRim12

/-! Christian Hissibini, private. Checked attachment certificate schedule. -/
namespace Erdos556External.C8MixedRimCover
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def cells : List (Cell sharedRows12 16) := [
  .shared ⟨[0,2,4,7,9],[⟨4,9,(0,2),2,true,false⟩,⟨4,9,(1,3),1,true,false⟩,⟨4,9,(8,10),4,false,false⟩,⟨4,9,(0,10),4,true,false⟩,⟨4,7,(5,11),1,false,false⟩,⟨0,9,(3,7),3,false,true⟩,⟨4,9,(1,7),3,true,true⟩,⟨2,9,(6,8),4,false,true⟩,⟨4,7,(3,11),1,true,false⟩,⟨4,9,(1,11),3,true,false⟩,⟨4,9,(0,6),2,false,false⟩,⟨0,9,(4,8),4,false,true⟩,⟨4,9,(3,5),1,true,true⟩,⟨2,7,(4,10),2,false,false⟩,⟨4,9,(0,8),4,true,true⟩,⟨0,7,(3,9),3,false,false⟩,⟨4,9,(2,4),0,false,false⟩,⟨4,9,(7,11),3,false,false⟩,⟨2,9,(4,6),2,false,true⟩,⟨4,7,(1,9),3,true,false⟩,⟨4,7,(6,10),2,false,false⟩,⟨2,9,(5,7),3,false,true⟩,⟨4,9,(1,5),1,false,false⟩,⟨4,7,(2,10),2,true,false⟩,⟨4,9,(9,11),5,true,false⟩,⟨2,7,(5,9),3,false,false⟩,⟨4,9,(2,6),2,true,true⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,2,5,7,9],[⟨2,7,(0,2),0,false,false⟩,⟨2,9,(1,3),1,false,false⟩,⟨2,9,(8,10),4,true,true⟩,⟨2,7,(0,10),2,true,false⟩,⟨2,9,(5,11),3,false,false⟩,⟨0,9,(3,7),3,false,true⟩,⟨2,7,(1,11),1,true,false⟩,⟨2,9,(0,6),2,true,true⟩,⟨2,5,(4,8),2,false,false⟩,⟨0,5,(2,8),2,false,false⟩,⟨2,9,(7,9),5,false,false⟩,⟨2,9,(0,4),2,false,false⟩,⟨2,9,(3,5),1,false,true⟩,⟨2,7,(4,10),2,false,false⟩,⟨2,5,(0,8),2,true,false⟩,⟨2,5,(3,9),1,false,false⟩,⟨2,9,(2,4),0,false,true⟩,⟨2,9,(7,11),3,true,true⟩,⟨2,9,(4,6),2,false,true⟩,⟨2,5,(1,9),1,true,false⟩,⟨2,9,(6,10),4,false,false⟩,⟨2,9,(5,7),3,false,true⟩,⟨2,9,(1,5),1,true,true⟩,⟨2,5,(2,10),0,false,false⟩,⟨2,7,(9,11),3,true,false⟩,⟨2,7,(5,9),3,false,false⟩,⟨0,9,(2,6),2,false,true⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,2,5,7,10],[⟨5,10,(0,2),3,true,false⟩,⟨5,10,(1,3),2,true,false⟩,⟨2,7,(8,10),4,true,false⟩,⟨5,10,(0,10),5,true,false⟩,⟨2,7,(5,11),3,true,true⟩,⟨7,10,(3,7),0,false,false⟩,⟨5,10,(1,7),2,false,false⟩,⟨2,7,(6,8),4,false,false⟩,⟨7,10,(3,11),4,true,false⟩,⟨7,10,(2,8),1,false,false⟩,⟨2,7,(7,9),5,true,false⟩,⟨7,10,(0,4),3,true,false⟩,⟨5,10,(3,5),0,false,false⟩,⟨2,7,(4,10),2,false,false⟩,⟨5,10,(0,8),3,false,false⟩,⟨7,10,(3,9),4,true,true⟩,⟨5,10,(2,4),1,true,false⟩,⟨2,5,(7,11),3,true,false⟩,⟨5,10,(4,6),1,true,true⟩,⟨7,10,(1,9),2,false,false⟩,⟨2,7,(6,10),4,true,true⟩,⟨0,7,(5,7),5,false,false⟩,⟨7,10,(1,5),2,true,false⟩,⟨7,10,(2,10),5,true,false⟩,⟨5,10,(9,11),4,false,false⟩,⟨2,7,(5,9),3,false,false⟩,⟨7,10,(2,6),1,true,false⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,3,5,7,10],[⟨5,10,(0,2),3,true,false⟩,⟨5,10,(1,3),2,true,false⟩,⟨3,10,(8,10),5,false,false⟩,⟨5,10,(1,7),2,false,false⟩,⟨3,10,(6,8),3,false,true⟩,⟨7,10,(3,11),4,true,false⟩,⟨5,10,(1,11),4,true,false⟩,⟨3,10,(0,6),3,false,false⟩,⟨7,10,(4,8),3,true,true⟩,⟨7,10,(2,8),1,false,false⟩,⟨3,10,(7,9),4,false,true⟩,⟨7,10,(0,4),3,true,false⟩,⟨5,10,(3,5),0,false,false⟩,⟨0,7,(4,10),2,true,true⟩,⟨5,10,(0,8),3,false,false⟩,⟨7,10,(3,9),4,true,true⟩,⟨5,10,(2,4),1,true,false⟩,⟨3,10,(7,11),4,false,false⟩,⟨5,10,(4,6),1,true,true⟩,⟨7,10,(1,9),2,false,false⟩,⟨0,3,(6,10),2,true,false⟩,⟨3,10,(5,7),2,false,true⟩,⟨7,10,(1,5),2,true,false⟩,⟨7,10,(2,10),5,true,false⟩,⟨5,10,(9,11),4,false,false⟩,⟨0,7,(5,9),3,true,true⟩,⟨7,10,(2,6),1,true,false⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,3,5,8,10],[⟨5,10,(0,2),3,true,false⟩,⟨5,10,(1,3),2,true,false⟩,⟨3,10,(8,10),5,false,false⟩,⟨5,10,(0,10),5,true,false⟩,⟨3,8,(5,11),2,false,false⟩,⟨5,10,(3,7),2,true,true⟩,⟨5,10,(1,7),2,false,false⟩,⟨3,10,(6,8),3,false,true⟩,⟨5,8,(3,11),2,true,false⟩,⟨5,10,(1,11),4,true,false⟩,⟨5,8,(0,6),1,false,false⟩,⟨0,5,(4,8),4,true,true⟩,⟨5,10,(2,8),3,true,true⟩,⟨3,10,(7,9),4,false,true⟩,⟨5,8,(0,4),1,true,false⟩,⟨0,5,(3,9),3,true,true⟩,⟨5,10,(2,4),1,true,false⟩,⟨5,8,(7,11),2,false,false⟩,⟨5,10,(4,6),1,true,true⟩,⟨5,10,(1,9),4,true,true⟩,⟨3,8,(6,10),3,false,false⟩,⟨3,10,(5,7),2,false,true⟩,⟨5,8,(1,5),0,false,false⟩,⟨5,8,(2,10),3,true,false⟩,⟨5,10,(9,11),4,false,false⟩,⟨0,3,(5,9),3,true,false⟩,⟨5,10,(2,6),1,false,false⟩],by constructor <;> decide +kernel⟩,
]
private theorem allProfiles : C8FastRimProfiles.normalized 12 5=cells.map profile := by decide +kernel

theorem bound12At5 {n : Nat} (G : Graph n) (f : Fin 12 → Fin n) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast 13) (avoid : ¬ContainsExact G 8) (x : Fin n)
    (away : ∀ i,x≠f i) (hits : 5≤G.neighbourCountOn f x) : (G.induced f).edgeCount≤16 :=
  actual G f (by decide) once rim longest avoid x away (by decide) hits
    sharedRows12 sharedCheck12 cells (allProfiles ▸ List.Subset.refl _)

#print axioms bound12At5
end Erdos556External.C8MixedRimCover
