module
import all Odd29OrdinaryLongNumbers
import all Odd29LateRows

namespace Erdos556External.Odd29Modes
open Odd29OrdinaryLongNumbers
set_option autoImplicit false
set_option maxHeartbeats 5000000

def ordinary (s : Nat) : Mode :=
  if Odd29LateRows.thinBand s then
    if s≤121 then .narrow42
    else if s+33≤4*Odd29Ramp.minimumDegree 29 s then .narrow46 else .narrow47
  else if Odd29LateRows.narrowBand s then .low22
  else if Odd29LateRows.peakBand s then .paid23
  else if Odd29LateRows.paidBand s then .paid25
  else if s+13≤4*Odd29Ramp.minimumDegree 29 s then .wide13 else .wide12

private def Ledger (s : Nat) : Prop :=
  let d := Odd29Ramp.minimumDegree 29 s
  let mode := ordinary s
  stock mode≤d ∧ s+margin mode≤4*d ∧ links mode=Odd29LateRows.links s ∧
    36≤d ∧ 21≤links mode ∧ s+12≤4*d

private instance (s : Nat) : Decidable (Ledger s) := by unfold Ledger;infer_instance

theorem checked (s : Fin 234) (lo : 117≤s.val) : Ledger s.val := by
  have rows (j : Fin 15) : ∀ off : Fin 16,
      117≤16*j.val+off.val → 16*j.val+off.val≤233 → Ledger (16*j.val+off.val) := by
    have cases : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4 ∨ j.val=5 ∨ j.val=6 ∨
        j.val=7 ∨ j.val=8 ∨ j.val=9 ∨ j.val=10 ∨ j.val=11 ∨ j.val=12 ∨ j.val=13 ∨ j.val=14 := by omega
    rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
      rw [h] <;> decide +kernel
  let j : Fin 15 := ⟨s.val/16,by have h:=s.isLt;omega⟩
  let off : Fin 16 := ⟨s.val%16,by omega⟩
  have sum : 16*j.val+off.val=s.val := by dsimp [j,off];omega
  rw [←sum]
  exact rows j off (by omega) (by have h:=s.isLt;omega)


#print axioms checked
end Erdos556External.Odd29Modes
