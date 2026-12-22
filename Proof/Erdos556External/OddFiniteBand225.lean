module
import all Erdos556External.Odd112Ramsey
import all Erdos556External.Odd123Ramsey
import all Erdos556External.Odd112SeparatorExecutableBridge
import all Erdos556External.Odd112OrderedSeparator
import all Erdos556.RamseyBridge

/-! Christian Hissibini, private. Each subrange has a graph proof and
a verified translation from its finite Boolean separators. -/
namespace Erdos556External.OddFiniteBand225

open Erdos556
set_option autoImplicit false

def through122 (m : Nat) : Bool :=
  Odd112SeparatorExecutable.checkTwo m && Odd112OrderedSeparator.checkOrdered m

def from123 (m : Nat) : Bool :=
  Odd123TwoCutCheck.verify m && Odd123TripleCheck.verify m

theorem annex_of_checked_rows
    (first : ∀ m,112≤m → m≤122 → through122 m=true)
    (last : ∀ m,123≤m → m≤127 → from123 m=true)
    (n : Nat) (lower : 225≤n) (upper : n≤255) (odd : n%2=1) :
    AnnexA n (4*n-3) := by
  by_cases short : n≤245
  · have checked := Bool.and_eq_true_iff.mp (first (n/2) (by omega) (by omega))
    have two : Odd112TwoCutCertificate.verify (n/2)=true := by
      rw [←Odd112SeparatorExecutableBridge.check_two_eq]
      exact checked.1
    have three : Odd112TripleCertificate.verify (n/2)=true := by
      rw [←Odd112SeparatorExecutableBridge.check_three_eq]
      exact Odd112OrderedSeparator.all_three_of_ordered checked.2
    exact Odd112Ramsey.annexA_extension n lower short odd two three
  have checked := Bool.and_eq_true_iff.mp (last (n/2) (by omega) (by omega))
  exact Odd123Ramsey.annexA_extension n (by omega) upper odd checked.1 checked.2

#print axioms annex_of_checked_rows

end Erdos556External.OddFiniteBand225
