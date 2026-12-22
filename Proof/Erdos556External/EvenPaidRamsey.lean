module
import all Erdos556External.Even41DetourCertificate
import all Erdos556External.Even47Ramsey
import all Erdos556External.EvenPaidBicycle
import all Erdos556.RamseyBridge

/-! Christian Hissibini, private candidate. Use the paid profile
on the actual colour graph. A row certificate will supply the only
premise beyond the target order interval. -/
namespace Erdos556External.EvenPaidRamsey

open Erdos556
set_option autoImplicit false

theorem ramsey_half {k : Nat} (large : 41≤k) (upper : k≤46)
    (profile : EvenPaidNumerics.Profile k) : RamseyProperty (2*k) (4*(2*k)-3) :=
  EvenPaidBicycle.ramsey_from_paid_profile large profile
    (Even47Ramsey.close_detour (Even41DetourCertificate.all_checked large upper))

theorem annexA_from_profile (n : Nat) (lower : 82≤n) (upper : n≤92) (even : n%2=0)
    (candidate : Nonempty (EvenPaidNumerics.Profile (n/2))) : AnnexA n (4*n-3) := by
  obtain ⟨profile⟩ := candidate
  have exactLength : 2*(n/2)=n := by omega
  have result := ramsey_half (by omega : 41≤n/2) (by omega : n/2≤46) profile
  rw [exactLength] at result
  exact (annexA_iff_ramseyProperty (by omega)).mpr result

#print axioms ramsey_half
#print axioms annexA_from_profile

end Erdos556External.EvenPaidRamsey
