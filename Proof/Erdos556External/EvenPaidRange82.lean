module
import all Erdos556External.EvenPaidRamsey
import all Erdos556External.EvenPaidProfileData41
import all Erdos556External.EvenPaidProfileData42
import all Erdos556External.EvenPaidProfileData43
import all Erdos556External.EvenPaidProfileData44
import all Erdos556External.EvenPaidProfileData45
import all Erdos556External.EvenPaidProfileData46

/-! Christian Hissibini, private. The finite profiles supply the
remaining premises of the paid separator route. -/
namespace Erdos556External.EvenPaidRange82

open Erdos556
set_option autoImplicit false

private theorem profile (k : Nat) (lower : 41≤k) (upper : k≤46) :
    Nonempty (EvenPaidNumerics.Profile k) := by
  have cases : k=41 ∨ k=42 ∨ k=43 ∨ k=44 ∨ k=45 ∨ k=46 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact EvenPaidProfileData41.profile
  · exact EvenPaidProfileData42.profile
  · exact EvenPaidProfileData43.profile
  · exact EvenPaidProfileData44.profile
  · exact EvenPaidProfileData45.profile
  · exact EvenPaidProfileData46.profile

theorem annexA_extension (n : Nat) (lower : 82≤n) (upper : n≤92) (even : n%2=0) :
    AnnexA n (4*n-3) :=
  EvenPaidRamsey.annexA_from_profile n lower upper even
    (profile (n/2) (by omega) (by omega))

theorem ramsey_extension (n : Nat) (lower : 82≤n) (upper : n≤92) (even : n%2=0) :
    RamseyProperty n (4*n-3) :=
  (annexA_iff_ramseyProperty (by omega)).mp (annexA_extension n lower upper even)

theorem least_order (n : Nat) (lower : 82≤n) (upper : n≤92) (even : n%2=0) :
    ∃ r : Nat, IsCycleRamseyNumber n r ∧ r≤4*n-3 :=
  leastCycleRamseyOrder (ramsey_extension n lower upper even)

#print axioms ramsey_extension
#print axioms annexA_extension
#print axioms least_order

end Erdos556External.EvenPaidRange82
