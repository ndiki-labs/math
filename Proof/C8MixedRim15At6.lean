module
import all C8MixedRimCover
import all C8SharedRim15

/-! Christian Hissibini, private. Checked attachment certificate schedule. -/
namespace Erdos556External.C8MixedRimCover
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def cells : List (Cell sharedRows15 27) := [
  .shared ⟨[0,2,5,7,10,12],[⟨5,12,(1,13),4,true,false⟩,⟨5,10,(3,7),2,true,true⟩,⟨5,12,(8,10),3,false,true⟩,⟨5,10,(8,12),3,false,false⟩,⟨7,12,(10,14),3,false,false⟩,⟨5,12,(0,12),5,true,false⟩,⟨7,12,(4,14),3,true,false⟩,⟨2,10,(0,13),2,true,false⟩,⟨7,10,(8,14),1,false,false⟩,⟨5,12,(1,4),1,true,false⟩,⟨2,12,(3,8),1,false,true⟩,⟨2,10,(1,14),1,true,false⟩,⟨7,12,(0,9),2,false,false⟩,⟨0,7,(2,4),2,false,true⟩,⟨7,10,(3,9),4,true,true⟩,⟨5,12,(2,5),0,false,false⟩,⟨2,12,(4,9),2,false,true⟩,⟨5,12,(2,14),3,true,false⟩,⟨7,12,(1,6),1,true,false⟩,⟨0,7,(3,5),3,false,true⟩,⟨2,10,(4,13),2,false,false⟩,⟨2,10,(3,6),1,false,true⟩,⟨2,12,(5,10),3,false,true⟩,⟨5,10,(4,6),1,true,true⟩,⟨2,12,(5,14),3,false,false⟩,⟨2,10,(4,7),2,false,true⟩,⟨7,12,(0,5),2,true,false⟩,⟨2,10,(5,8),3,false,true⟩,⟨2,12,(7,12),5,false,false⟩,⟨2,10,(6,9),4,false,true⟩,⟨2,7,(8,13),4,true,false⟩,⟨5,12,(7,9),2,false,true⟩,⟨5,10,(2,8),3,true,true⟩,⟨2,10,(7,10),5,false,false⟩,⟨2,7,(9,14),3,true,false⟩,⟨0,7,(8,11),4,true,false⟩,⟨5,10,(0,10),5,true,false⟩,⟨5,12,(9,11),4,false,true⟩,⟨7,12,(4,10),3,true,true⟩,⟨0,7,(9,12),3,true,false⟩,⟨10,12,(1,11),1,false,false⟩,⟨0,7,(10,13),2,true,false⟩,⟨10,12,(6,11),4,true,true⟩,⟨7,12,(11,13),4,false,false⟩,⟨0,10,(3,12),3,false,false⟩,⟨0,7,(11,14),1,true,false⟩,⟨7,12,(3,13),4,true,false⟩,⟨2,10,(12,14),3,true,false⟩,⟨5,10,(7,13),2,false,false⟩],by constructor <;> decide +kernel⟩,
  .shared ⟨[0,3,5,8,10,13],[⟨3,10,(1,13),2,true,false⟩,⟨5,10,(3,7),2,true,true⟩,⟨3,10,(8,10),5,false,false⟩,⟨5,10,(8,12),3,false,false⟩,⟨5,13,(0,2),3,true,false⟩,⟨8,13,(1,10),2,false,false⟩,⟨3,10,(0,12),3,true,false⟩,⟨8,13,(4,14),4,true,false⟩,⟨5,13,(1,3),2,true,false⟩,⟨10,13,(2,11),1,false,false⟩,⟨0,8,(1,4),1,false,true⟩,⟨8,13,(3,8),0,false,false⟩,⟨3,13,(1,5),2,false,false⟩,⟨0,10,(2,13),2,false,false⟩,⟨0,8,(2,5),2,false,true⟩,⟨8,10,(4,9),4,true,true⟩,⟨3,10,(2,14),1,true,false⟩,⟨8,13,(1,6),2,true,false⟩,⟨0,8,(3,6),3,false,true⟩,⟨3,13,(5,10),2,false,true⟩,⟨0,8,(4,7),4,false,true⟩,⟨8,13,(0,5),3,true,false⟩,⟨3,10,(5,7),2,false,true⟩,⟨3,13,(0,6),3,false,false⟩,⟨5,13,(5,8),0,false,true⟩,⟨3,13,(7,12),4,false,true⟩,⟨3,10,(6,8),3,false,true⟩,⟨5,13,(1,7),2,false,false⟩,⟨5,13,(6,9),1,false,true⟩,⟨3,13,(8,13),5,false,false⟩,⟨8,13,(7,9),1,true,true⟩,⟨5,10,(2,8),3,true,true⟩,⟨5,13,(7,10),2,false,true⟩,⟨8,10,(9,14),1,false,false⟩,⟨5,13,(8,11),3,false,true⟩,⟨5,10,(0,10),5,true,false⟩,⟨5,13,(9,12),4,false,true⟩,⟨5,10,(1,11),4,true,false⟩,⟨0,8,(10,12),3,true,false⟩,⟨8,13,(5,11),3,true,true⟩,⟨5,13,(10,13),5,false,false⟩,⟨3,13,(6,11),3,false,true⟩,⟨0,8,(11,13),2,true,false⟩,⟨0,10,(3,12),3,false,false⟩,⟨3,10,(11,14),4,true,false⟩,⟨8,13,(3,13),5,true,false⟩,⟨8,13,(12,14),4,false,false⟩,⟨5,10,(7,13),2,false,false⟩,⟨3,10,(0,3),0,false,false⟩,⟨8,13,(2,7),1,true,false⟩,⟨10,13,(6,12),4,true,true⟩],by constructor <;> decide +kernel⟩,
]
private theorem allProfiles : C8FastRimProfiles.normalized 15 6=cells.map profile := by decide +kernel

theorem bound15At6 {n : Nat} (G : Graph n) (f : Fin 15 → Fin n) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast 16) (avoid : ¬ContainsExact G 8) (x : Fin n)
    (away : ∀ i,x≠f i) (hits : 6≤G.neighbourCountOn f x) : (G.induced f).edgeCount≤27 :=
  actual G f (by decide) once rim longest avoid x away (by decide) hits
    sharedRows15 sharedCheck15 cells (allProfiles ▸ List.Subset.refl _)

#print axioms bound15At6
end Erdos556External.C8MixedRimCover
