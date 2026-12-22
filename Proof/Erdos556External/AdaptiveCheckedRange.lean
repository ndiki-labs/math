module
import all Erdos556External.AdaptiveTwoCutExecutableSound
import all Erdos556External.OddAdaptiveRamsey
import all Erdos556.RamseyBridge

/-! Christian Hissibini, private. A bounded table of exact reflected
separator checks supplies the single remaining premise of the
adaptive Ramsey proof. -/
namespace Erdos556External.AdaptiveCheckedRange

open Erdos556 AdaptiveTwoCutExecutable
set_option autoImplicit false

def checked (lo width : Nat) : Bool :=
  (List.range width).all fun d =>
    (List.range (blocks (lo+d))).all (slice (lo+d))

theorem verify_of_checked {lo width m : Nat} (large : 128≤m) (lower : lo≤m)
    (upper : m<lo+width) (passed : checked lo width=true) :
    AdaptiveTwoCutChecker.verify m=true := by
  apply AdaptiveTwoCutExecutableSound.rows_checked large
  intro i bound
  have entry := List.all_eq_true.mp passed (m-lo) (List.mem_range.mpr (by omega : m-lo<width))
  rw [Nat.add_sub_of_le lower] at entry
  exact List.all_eq_true.mp entry i (List.mem_range.mpr bound)

theorem ramsey_extension {lo width : Nat}
    (passed : checked lo width=true) (n : Nat) (large : 257≤n)
    (within : lo≤n/2 ∧ n/2<lo+width) (odd : n%2=1) :
    RamseyProperty n (4*n-3) :=
  (annexA_iff_ramseyProperty (by omega)).mp
    (OddAdaptiveRamsey.annexA_extension n large odd
      (verify_of_checked (by omega) within.1 within.2 passed))

theorem least_order {lo width : Nat}
    (passed : checked lo width=true) (n : Nat) (large : 257≤n)
    (within : lo≤n/2 ∧ n/2<lo+width) (odd : n%2=1) :
    ∃ r : Nat, IsCycleRamseyNumber n r ∧ r≤4*n-3 :=
  leastCycleRamseyOrder (ramsey_extension passed n large within odd)

#print axioms verify_of_checked
#print axioms ramsey_extension
#print axioms least_order

end Erdos556External.AdaptiveCheckedRange
