module
import all Erdos556.RamseyBridge
import all Odd65HeadConnectivity
import all Odd65CutNumbers
import all Odd65Cert65Cuts
import all Odd65Cert66Cuts
import all Odd65Cert65Head
import all Odd65Cert66Head
import all Odd65Cert65Pairs
import all Odd65Cert66Pairs

/-! Christian Hissibini, private. The exact C₁₃₁ and C₁₃₃ branches on real symmetric colorings. -/
namespace Erdos556External.OddRange131

open Erdos556
set_option autoImplicit false

private theorem at_index (m : Nat) (low : 65≤m) (high : m≤66) :
    AnnexA (2*m+1) (8*m+1) := by
  have cases : m=65 ∨ m=66 := by omega
  rcases cases with rfl|rfl
  · exact Odd65HeadConnectivity.annexA_from_certificates (by decide) (by decide)
      Odd65Cert65Pairs.pairs Odd65Cert65Head.triples
      (Odd65CutNumbers.checked_cut_certificate (by decide) Odd65Cert65Cuts.covers)
  exact Odd65HeadConnectivity.annexA_from_certificates (by decide) (by decide)
    Odd65Cert66Pairs.pairs Odd65Cert66Head.triples
    (Odd65CutNumbers.checked_cut_certificate (by decide) Odd65Cert66Cuts.covers)

theorem annexA_extension (n : Nat) (lower : 131≤n) (upper : n≤133) (odd : n%2=1) :
    AnnexA n (4*n-3) := by
  let m := n/2
  have index := at_index m (by dsimp [m];omega) (by dsimp [m];omega)
  rwa [show 2*m+1=n by dsimp [m];omega,show 8*m+1=4*n-3 by dsimp [m];omega] at index

theorem ramsey_extension (n : Nat) (lower : 131≤n) (upper : n≤133) (odd : n%2=1) :
    RamseyProperty n (4*n-3) :=
  (annexA_iff_ramseyProperty (by omega)).mp (annexA_extension n lower upper odd)

theorem least_order (n : Nat) (lower : 131≤n) (upper : n≤133) (odd : n%2=1) :
    ∃ r : Nat,IsCycleRamseyNumber n r ∧ r≤4*n-3 :=
  leastCycleRamseyOrder (ramsey_extension n lower upper odd)

#check ramsey_extension
#print axioms ramsey_extension
#print axioms annexA_extension
#print axioms least_order
end Erdos556External.OddRange131
