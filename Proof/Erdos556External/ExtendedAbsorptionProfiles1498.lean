module
import all Erdos556External.ExtendedCoupledProfiles1498

/-! Private necessary R65 numerical obligations for the rare-bridge and
initial-small-block absorption branches. Christian Hissibini. Only the
actual bounded interfaces in the checked dependency slice are selected.
No graph, reserve, path or Ramsey conclusion is proved by this table.
-/
namespace Erdos556External.ExtendedAbsorptionProfiles1498
open Erdos556 ReserveWindow798
set_option autoImplicit false

def Valid (m : Nat) : Prop :=
  2000*(2*m+60)+740*m+6000<1000*(2*ExtendedCoupledProfiles1498.L m) ∧
  SourceParityAttachments798.cliqueCeiling m+694≤ExtendedCoupledProfiles1498.L m ∧
  2000*(m+111+3*(m/10))+740*m+610000<1000*(2*ExtendedCoupledProfiles1498.L m)
instance (m : Nat) : Decidable (Valid m) := inferInstanceAs (Decidable (_ ∧ _))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem profiles_check : ∀ i : Fin 176,Valid (1323+i.val) := by decide

theorem valid_profile {m : Nat} (lower : 1323≤m) (upper : m≤1498) : Valid m := by
  have actual := profiles_check ⟨m-1323,by omega⟩
  have same : 1323+(m-1323)=m := by omega
  rw [same] at actual
  exact actual

#check valid_profile
#print axioms valid_profile
end Erdos556External.ExtendedAbsorptionProfiles1498
