module
import all Erdos556External.Odd111Ramsey
import all Erdos556External.Odd112SeparatorExecutableBridge
import all Erdos556External.Odd223TwoCutNumbers
import all Erdos556External.Odd223ThreeCutNumbers
import all Erdos556.RamseyBridge

/-! Christian Hissibini, private candidate. Compose the finite
arithmetic certificates with the actual graph proof for C223. -/
namespace Erdos556External.Odd223Ramsey

open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 223 889 := by
  apply Odd111Ramsey.ramsey
  · rw [← Odd112SeparatorExecutableBridge.check_two_eq]
    exact Odd223TwoCutNumbers.checked
  · rw [← Odd112SeparatorExecutableBridge.check_three_eq]
    exact Odd223ThreeCutNumbers.checked

theorem annexA : AnnexA 223 (4*223-3) :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 223 r ∧ r≤4*223-3 :=
  leastCycleRamseyOrder ramsey

#print axioms ramsey
#print axioms annexA
#print axioms least_order

end Erdos556External.Odd223Ramsey
