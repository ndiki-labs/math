module
import all Erdos556.RamseyBridge
import all Erdos556External.Odd153RampHeadConnectivity
import all Erdos556External.Odd153RampCutNumbers
import all Erdos556External.OddFinite153_76_covers
import all Erdos556External.OddFinite153_76_pairs
import all Erdos556External.OddFinite153_76_triples
import all Erdos556External.OddFinite153_76_detours

/-! Christian Hissibini, private. The shortened ramp for C153 uses
only three and four detour sectors. All checks reduce in the kernel. -/
namespace Erdos556External.OddRange153

open Erdos556 Odd153RampCuts Odd153RampCutNumbers FiniteBooleanRows
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem annexA_extension (n : Nat) (lower : 153≤n) (upper : n≤153) (_odd : n%2=1) :
    AnnexA n (4*n-3) := by
  have exactLength : n=153 := by omega
  subst n
  exact Odd153RampHeadConnectivity.annexA_from_certificates OddFinite153_76_pairs.pairs_76
    OddFinite153_76_triples.triples_76
    (checked_cut_certificate (by decide) OddFinite153_76_covers.covers_76)
    OddFinite153_76_detours.detours_76.1 OddFinite153_76_detours.detours_76.2

theorem ramsey_extension (n : Nat) (lower : 153≤n) (upper : n≤153) (odd : n%2=1) :
    RamseyProperty n (4*n-3) :=
  (annexA_iff_ramseyProperty (by omega)).mp (annexA_extension n lower upper odd)

theorem least_order (n : Nat) (lower : 153≤n) (upper : n≤153) (odd : n%2=1) :
    ∃ r : Nat, IsCycleRamseyNumber n r ∧ r≤4*n-3 :=
  leastCycleRamseyOrder (ramsey_extension n lower upper odd)

#print axioms ramsey_extension
#print axioms annexA_extension
#print axioms least_order

end Erdos556External.OddRange153
