module
import all Erdos556External.Odd112Departure
import all Erdos556External.OddAdaptiveRamsey

/-! Christian Hissibini, private. The eleven odd lengths 225 through
245 follow from the two checked separator budgets and the actual
two-cut colouring argument. The numerical premises are explicit. -/
namespace Erdos556External.Odd112Ramsey

open Erdos556
set_option autoImplicit false

theorem ramsey_m {m : Nat} (large : 112≤m) (upper : m≤122)
    (twoChecked : Odd112TwoCutCertificate.verify m=true)
    (threeChecked : Odd112TripleCertificate.verify m=true) :
    RamseyProperty (2*m+1) (8*m+1) :=
  OddAdaptiveRamsey.ramsey_of_departure large
    (Odd112Departure.from_core (by omega) upper twoChecked threeChecked)

theorem annexA_extension (n : Nat) (lower : 225≤n) (upper : n≤245) (odd : n%2=1)
    (twoChecked : Odd112TwoCutCertificate.verify (n/2)=true)
    (threeChecked : Odd112TripleCertificate.verify (n/2)=true) : AnnexA n (4*n-3) := by
  let m := n/2
  have exactLength : n=2*m+1 := by dsimp only [m];omega
  have large : 112≤m := by dsimp only [m];omega
  have ceiling : m≤122 := by dsimp only [m];omega
  have exactOrder : 4*n-3=8*m+1 := by omega
  rw [exactOrder,exactLength]
  exact (annexA_iff_ramseyProperty (by omega)).mpr (ramsey_m large ceiling twoChecked threeChecked)

#print axioms ramsey_m
#print axioms annexA_extension

end Erdos556External.Odd112Ramsey
