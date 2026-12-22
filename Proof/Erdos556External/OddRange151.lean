module
import all Erdos556.RamseyBridge
import all Erdos556External.OddShortRamp72HeadConnectivity
import all Erdos556External.OddFiniteShort72Detours
import all Erdos556External.OddFiniteShort72_75_head
import all Erdos556External.OddFiniteShort72_75_covers

/-! Christian Hissibini, private. Exact three-colour Ramsey upper
bound for the two odd lengths at the end of the 70–75 interval. -/
namespace Erdos556External.OddRange151

open Erdos556
set_option autoImplicit false

private theorem at_index (m : Nat) (low : 75≤m) (high : m≤75) :
    AnnexA (2*m+1) (8*m+1) := by
  have fixed : m=75 := by omega
  subst m
  · exact (OddShortRamp72HeadConnectivity.annexA_from_certificates
      (m:=75) (by decide) (by decide)
      OddFiniteShort72_75_head.pairs OddFiniteShort72_75_head.triples
      (OddShortRamp72CutNumbers.checked_cut_certificate (by decide) OddFiniteShort72_75_covers.covers)
      (OddFiniteShort72Detours.all_detours 75 3 (by decide) (by decide) (Or.inl rfl))
      (OddFiniteShort72Detours.all_detours 75 4 (by decide) (by decide) (Or.inr rfl)))

theorem annexA_extension (n : Nat) (lower : 151≤n) (upper : n≤151) (odd : n%2=1) :
    AnnexA n (4*n-3) := by
  let m := n/2
  have index := at_index m (by dsimp [m];omega) (by dsimp [m];omega)
  rwa [show 2*m+1=n by dsimp [m];omega,show 8*m+1=4*n-3 by dsimp [m];omega] at index

theorem ramsey_extension (n : Nat) (lower : 151≤n) (upper : n≤151) (odd : n%2=1) :
    RamseyProperty n (4*n-3) :=
  (annexA_iff_ramseyProperty (by omega)).mp (annexA_extension n lower upper odd)

theorem least_order (n : Nat) (lower : 151≤n) (upper : n≤151) (odd : n%2=1) :
    ∃ r : Nat,IsCycleRamseyNumber n r ∧ r≤4*n-3 :=
  leastCycleRamseyOrder (ramsey_extension n lower upper odd)

#print axioms ramsey_extension
#print axioms annexA_extension
#print axioms least_order
end Erdos556External.OddRange151
