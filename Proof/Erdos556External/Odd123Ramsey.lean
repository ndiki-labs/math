module
import all Erdos556External.Odd123Departure
import all Erdos556External.OddAdaptiveRamsey

/-! Christian Hissibini, private. The five odd lengths 247 through 255
use the same saturated two-cut argument. The two finite separator
checks remain explicit at the exact Ramsey and Annex A roots. -/
namespace Erdos556External.Odd123Ramsey

open Erdos556
set_option autoImplicit false

theorem ramsey_m {m : Nat} (large : 123≤m) (upper : m≤127)
    (twoChecked : Odd123TwoCutCheck.verify m=true) (threeChecked : Odd123TripleCheck.verify m=true) :
    RamseyProperty (2*m+1) (8*m+1) :=
  OddAdaptiveRamsey.ramsey_of_departure (by omega)
    (Odd123Departure.from_core large upper twoChecked threeChecked)

theorem annexA_extension (n : Nat) (lower : 247≤n) (upper : n≤255) (odd : n%2=1)
    (twoChecked : Odd123TwoCutCheck.verify (n/2)=true)
    (threeChecked : Odd123TripleCheck.verify (n/2)=true) : AnnexA n (4*n-3) := by
  let m := n/2
  have exactLength : n=2*m+1 := by dsimp only [m];omega
  have large : 123≤m := by dsimp only [m];omega
  have ceiling : m≤127 := by dsimp only [m];omega
  have exactOrder : 4*n-3=8*m+1 := by omega
  rw [exactOrder,exactLength]
  exact (annexA_iff_ramseyProperty (by omega)).mpr (ramsey_m large ceiling twoChecked threeChecked)

#print axioms ramsey_m
#print axioms annexA_extension

end Erdos556External.Odd123Ramsey
