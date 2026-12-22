module
import all C8AnchorCells

/-! Christian Hissibini, private. Anchored rim certificates of length 18. -/
namespace Erdos556External.C8AnchorProfile
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def cells18 : List (Cell (rimDataForAnchor% Erdos556External.C8RimCover.rows18) 64) := [
  ⟨[0,2,4,7,9,11],[⟨0,4,(2,15),3,true,true⟩],by decide +kernel⟩,
  ⟨[0,2,4,7,11,15],[⟨7,15,(2,15),5,true,false⟩],by decide +kernel⟩,
  ⟨[0,2,4,9,11,13],[⟨0,4,(2,15),3,true,true⟩],by decide +kernel⟩,
  ⟨[0,2,4,11,13,15],[⟨0,4,(2,15),3,true,true⟩],by decide +kernel⟩,
  ⟨[0,2,5,7,9,16],[⟨5,16,(1,3),2,true,false⟩,⟨9,16,(2,8),1,true,false⟩],by decide +kernel⟩,
  ⟨[0,2,5,7,10,15],[⟨7,15,(2,15),5,true,false⟩],by decide +kernel⟩,
  ⟨[0,2,5,9,13,16],[⟨5,13,(2,15),3,true,false⟩],by decide +kernel⟩,
  ⟨[0,2,5,10,13,15],[⟨5,13,(2,15),3,true,false⟩],by decide +kernel⟩,
  ⟨[0,2,7,9,11,16],[⟨2,7,(1,3),1,true,true⟩,⟨9,16,(2,8),1,true,false⟩],by decide +kernel⟩,
  ⟨[0,2,9,11,13,16],[⟨13,16,(1,15),2,false,false⟩,⟨0,9,(0,4),0,false,true⟩],by decide +kernel⟩,
  ⟨[0,3,5,7,10,14],[⟨0,10,(0,15),0,false,false⟩,⟨0,14,(11,16),2,true,true⟩],by decide +kernel⟩,
  ⟨[0,3,5,7,14,16],[⟨14,16,(2,15),1,false,false⟩],by decide +kernel⟩,
  ⟨[0,3,5,8,10,13],[⟨5,13,(2,15),3,true,false⟩],by decide +kernel⟩,
  ⟨[0,3,5,8,13,16],[⟨5,13,(2,15),3,true,false⟩],by decide +kernel⟩,
  ⟨[0,3,7,11,14,16],[⟨14,16,(2,15),1,false,false⟩],by decide +kernel⟩,
  ⟨[0,3,8,11,13,16],[⟨3,11,(2,15),1,true,false⟩],by decide +kernel⟩,
  ⟨[0,4,7,9,11,14],[⟨0,4,(2,15),3,true,true⟩],by decide +kernel⟩,
  ⟨[0,4,8,11,13,15],[⟨0,4,(2,15),3,true,true⟩],by decide +kernel⟩,
  ⟨[0,5,7,9,14,16],[⟨14,16,(2,15),1,false,false⟩],by decide +kernel⟩,
  ⟨[0,5,8,10,13,15],[⟨5,13,(2,15),3,true,false⟩],by decide +kernel⟩,
  ⟨[0,7,9,11,14,16],[⟨14,16,(2,15),1,false,false⟩],by decide +kernel⟩,
]

private theorem covers18 : normalized 18 6 = cells18.map Cell.profile := by decide +kernel

private theorem checked18 : validate
    (rimDataForAnchor% Erdos556External.C8RimCover.rows18) 64 6 (Cells.erase cells18)=true :=
  cells_validate cells18 (covers18 ▸ List.Subset.refl _)

theorem bound18 {n : Nat} (G : Graph n) (f : Fin 18 → Fin n) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast 19) (avoid : ¬ContainsExact G 8) (x : Fin n)
    (away : ∀ i,x≠f i) (hits : 6≤G.neighbourCountOn f x) : (G.induced f).edgeCount≤64 :=
  certified G f (by decide) once rim longest avoid x away (by decide) hits
    (rimDataForAnchor% Erdos556External.C8RimCover.rows18)
    (rimDataForAnchor% Erdos556External.C8RimCover.check18) (Cells.erase cells18) checked18

#print axioms bound18
end Erdos556External.C8AnchorProfile
