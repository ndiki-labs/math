module
import all Erdos556External.LowerCoupledProfiles701

/-! Private necessary R66 numerical obligations for the rare-bridge and
initial-small-block absorption branches. Christian Hissibini. Only the
actual bounded interfaces in the checked dependency slice are selected.
No graph, reserve, path or Ramsey conclusion is proved by this table.
-/
namespace Erdos556External.LowerAbsorptionProfiles701
open Erdos556 ReserveWindow798
set_option autoImplicit false

def Valid (m : Nat) : Prop :=
  2000*(2*m+60)+780*m+6000<1000*LowerCoupledProfiles701.cutSum m ∧
  SourceParityAttachments798.cliqueCeiling m+694≤LowerCoupledProfiles701.L m ∧
  2000*(m+111+3*(m/10))+780*m+478000<1000*LowerCoupledProfiles701.cutSum m
instance (m : Nat) : Decidable (Valid m) := inferInstanceAs (Decidable (_ ∧ _))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem profiles_check : ∀ i : Fin 97,Valid (701+i.val) := by decide

theorem valid_profile {m : Nat} (lower : 701≤m) (upper : m≤797) : Valid m := by
  have actual := profiles_check ⟨m-701,by omega⟩
  have same : 701+(m-701)=m := by omega
  rw [same] at actual
  exact actual

#check valid_profile
#print axioms valid_profile
end Erdos556External.LowerAbsorptionProfiles701
