module
import all Erdos556.RamseyBridge
import all Odd70HeadConnectivity
import all Odd70CutNumbers
import all Odd70Cert70Cuts
import all Odd70Cert71Cuts
import all Odd70Cert70Head
import all Odd70Cert71Head
import all Odd70Cert70Pairs
import all Odd70Cert71Pairs

/-! Christian Hissibini, private. The exact C₁₄₁ and C₁₄₃ branches on real symmetric colorings. -/
namespace Erdos556External.OddRange141

open Erdos556
set_option autoImplicit false

private theorem at_index (m : Nat) (low : 70≤m) (high : m≤71) :
    AnnexA (2*m+1) (8*m+1) := by
  have cases : m=70 ∨ m=71 := by omega
  rcases cases with rfl|rfl
  · exact Odd70HeadConnectivity.annexA_from_certificates (by decide) (by decide)
      Odd70Cert70Pairs.pairs Odd70Cert70Head.triples
      (Odd70CutNumbers.checked_cut_certificate (by decide) Odd70Cert70Cuts.covers)
  exact Odd70HeadConnectivity.annexA_from_certificates (by decide) (by decide)
    Odd70Cert71Pairs.pairs Odd70Cert71Head.triples
    (Odd70CutNumbers.checked_cut_certificate (by decide) Odd70Cert71Cuts.covers)

theorem annexA_extension (n : Nat) (lower : 141≤n) (upper : n≤143) (odd : n%2=1) :
    AnnexA n (4*n-3) := by
  let m := n/2
  have index := at_index m (by dsimp [m];omega) (by dsimp [m];omega)
  rwa [show 2*m+1=n by dsimp [m];omega,show 8*m+1=4*n-3 by dsimp [m];omega] at index

theorem ramsey_extension (n : Nat) (lower : 141≤n) (upper : n≤143) (odd : n%2=1) :
    RamseyProperty n (4*n-3) :=
  (annexA_iff_ramseyProperty (by omega)).mp (annexA_extension n lower upper odd)

theorem least_order (n : Nat) (lower : 141≤n) (upper : n≤143) (odd : n%2=1) :
    ∃ r : Nat,IsCycleRamseyNumber n r ∧ r≤4*n-3 :=
  leastCycleRamseyOrder (ramsey_extension n lower upper odd)

#check ramsey_extension
#print axioms ramsey_extension
#print axioms annexA_extension
#print axioms least_order
end Erdos556External.OddRange141
