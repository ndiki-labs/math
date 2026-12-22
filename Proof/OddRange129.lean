module
import all Erdos556.RamseyBridge
import all Odd64HeadConnectivity
import all Odd64CutNumbers
import all Odd64Cert64Cuts
import all Odd64Cert64Head
import all Odd64Cert64Pairs

/-! Christian Hissibini, private. Exact length 129 on the real symmetric
colorings of the complete graph of order 513. -/
namespace Erdos556External.OddRange129

open Erdos556
set_option autoImplicit false

private theorem exact_129 : AnnexA 129 513 :=
  Odd64HeadConnectivity.annexA_from_certificates (m:=64) (by decide) (by decide)
    Odd64Cert64Pairs.pairs Odd64Cert64Head.triples
    (Odd64CutNumbers.checked_cut_certificate (by decide) Odd64Cert64Cuts.covers)

theorem annexA_extension (n : Nat) (lower : 129≤n) (upper : n≤129) (_odd : n%2=1) :
    AnnexA n (4*n-3) := by
  have eq : n=129 := by omega
  subst n
  exact exact_129

theorem ramsey_extension (n : Nat) (lower : 129≤n) (upper : n≤129) (odd : n%2=1) :
    RamseyProperty n (4*n-3) :=
  (annexA_iff_ramseyProperty (by omega)).mp (annexA_extension n lower upper odd)

theorem least_order (n : Nat) (lower : 129≤n) (upper : n≤129) (odd : n%2=1) :
    ∃ r : Nat,IsCycleRamseyNumber n r ∧ r≤4*n-3 :=
  leastCycleRamseyOrder (ramsey_extension n lower upper odd)

#check ramsey_extension
#print axioms ramsey_extension
#print axioms annexA_extension
#print axioms least_order
end Erdos556External.OddRange129
