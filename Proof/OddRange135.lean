module
import all Erdos556.RamseyBridge
import all Odd67HeadConnectivity
import all Odd67CutNumbers
import all Odd67Cert67Cuts
import all Odd67Cert68Cuts
import all Odd67Cert69Cuts
import all Odd67Cert67Head
import all Odd67Cert68Head
import all Odd67Cert69Head
import all Odd67Cert67Pairs
import all Odd67Cert68Pairs
import all Odd67Cert69Pairs

/-! Christian Hissibini, private. The exact C₁₃₅, C₁₃₇ and C₁₃₉ branches on real symmetric colorings. -/
namespace Erdos556External.OddRange135

open Erdos556
set_option autoImplicit false

private theorem at_index (m : Nat) (low : 67≤m) (high : m≤69) :
    AnnexA (2*m+1) (8*m+1) := by
  have cases : m=67 ∨ m=68 ∨ m=69 := by omega
  rcases cases with rfl|rfl|rfl
  · exact Odd67HeadConnectivity.annexA_from_certificates (by decide) (by decide)
      Odd67Cert67Pairs.pairs Odd67Cert67Head.triples
      (Odd67CutNumbers.checked_cut_certificate (by decide) Odd67Cert67Cuts.covers)
  · exact Odd67HeadConnectivity.annexA_from_certificates (by decide) (by decide)
      Odd67Cert68Pairs.pairs Odd67Cert68Head.triples
      (Odd67CutNumbers.checked_cut_certificate (by decide) Odd67Cert68Cuts.covers)
  · exact Odd67HeadConnectivity.annexA_from_certificates (by decide) (by decide)
      Odd67Cert69Pairs.pairs Odd67Cert69Head.triples
      (Odd67CutNumbers.checked_cut_certificate (by decide) Odd67Cert69Cuts.covers)

theorem annexA_extension (n : Nat) (lower : 135≤n) (upper : n≤139) (odd : n%2=1) :
    AnnexA n (4*n-3) := by
  let m := n/2
  have index := at_index m (by dsimp [m];omega) (by dsimp [m];omega)
  rwa [show 2*m+1=n by dsimp [m];omega,show 8*m+1=4*n-3 by dsimp [m];omega] at index

theorem ramsey_extension (n : Nat) (lower : 135≤n) (upper : n≤139) (odd : n%2=1) :
    RamseyProperty n (4*n-3) :=
  (annexA_iff_ramseyProperty (by omega)).mp (annexA_extension n lower upper odd)

theorem least_order (n : Nat) (lower : 135≤n) (upper : n≤139) (odd : n%2=1) :
    ∃ r : Nat,IsCycleRamseyNumber n r ∧ r≤4*n-3 :=
  leastCycleRamseyOrder (ramsey_extension n lower upper odd)

#check ramsey_extension
#print axioms ramsey_extension
#print axioms annexA_extension
#print axioms least_order
end Erdos556External.OddRange135
