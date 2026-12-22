module
public meta import Lean.PrivateName
import all C8AnchorCells
import all C8FastRimProfiles
import all C8RimCoverOrder25Data

/-! Christian Hissibini, private. Anchored rim certificates of length 25. -/
namespace Erdos556External.C8AnchorProfile
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

macro "order26RimData25%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8RimCoverOrder25Data h.getId))

private def cells25 : List (Cell (order26RimData25% Erdos556External.C8RimCover.rows25) 113) := [
  ⟨[0,2,5,7,10,12,15,17,20,22],[⟨5,22,(0,3),2,true,false⟩,⟨7,20,(3,19),4,true,true⟩,⟨12,20,(0,12),0,false,false⟩,⟨12,20,(9,22),3,true,false⟩,⟨5,22,(0,22),5,true,false⟩,⟨7,22,(4,24),3,true,false⟩],by decide +kernel⟩,
  ⟨[0,3,5,8,10,13,15,18,20,23],[⟨15,23,(0,12),3,true,false⟩,⟨13,23,(9,22),4,true,true⟩,⟨3,20,(0,22),3,true,false⟩,⟨8,23,(4,24),4,true,false⟩,⟨5,23,(1,24),4,true,false⟩,⟨20,23,(1,18),2,true,false⟩],by decide +kernel⟩,
]

private theorem covers25 : C8FastRimProfiles.normalized 25 10 = cells25.map Cell.profile := by decide +kernel

private theorem checked25 : validate
    (order26RimData25% Erdos556External.C8RimCover.rows25) 113 10 (Cells.erase cells25)=true :=
  cells_validate cells25 (by
    intro a ha
    rw [←covers25]
    exact C8FastRimProfiles.covers 25 10 ha)

theorem bound25At10For26 {n : Nat} (G : Graph n) (f : Fin 25 → Fin n) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast 26) (avoid : ¬ContainsExact G 8) (x : Fin n)
    (away : ∀ i,x≠f i) (hits : 10≤G.neighbourCountOn f x) : (G.induced f).edgeCount≤113 :=
  certified G f (by decide) once rim longest avoid x away (by decide) hits
    (order26RimData25% Erdos556External.C8RimCover.rows25)
    (order26RimData25% Erdos556External.C8RimCover.check25) (Cells.erase cells25) checked25

#print axioms bound25At10For26
end Erdos556External.C8AnchorProfile
