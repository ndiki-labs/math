module
import all Erdos556External.OddRamp83Head
import all Erdos556External.OddRamp83HeadTripleGraph
import all Erdos556External.OddRamp83HeadTwoGraph
import all Erdos556External.OddRamp83SmallCut
import all Erdos556External.OddRamp83Ramsey

/-! Christian Hissibini, private. Exclude every head separator in the
actual colour graph and transport connectivity on the identical vertices. -/
namespace Erdos556External.OddRamp83HeadConnectivity

open Erdos556 RamseyC9 SimpleGraph VariableInitialPaths
set_option autoImplicit false

theorem connected {m : Nat} (large : 83≤m)
    (pairs : OddRamp83HeadTwoNumbers.verify m=true)
    (triples : OddRamp83HeadTriple.verify m=true) :
    OddRamp83Ramsey.HeadConnectivity m := by
  intro colour sym c absence K head D few
  let H := OddRamp83Head.to_fixed_core large absence K head
  have identity : H.vertices=K.vertices := OddRamp83Head.vertices_preserved large absence K head
  have headH : H.vertices.length<4*m+9 := by rwa [identity]
  have one := OddRamp83SmallCut.connected_after_one large (by decide : 10≤13)
    (by omega : 2*13+1≤m) absence H
  have robust (S : Set {v : Fin (8*m+1) // v∈H.vertices}) (small : S.ncard≤1) :
      ((coreGraph H).induce Sᶜ).Connected := one S small
  by_contra disconnected
  have disconnectedH : ∃ S : Set {v : Fin (8*m+1) // v∈H.vertices},
      S.ncard≤29 ∧ ¬((coreGraph H).induce Sᶜ).Connected := by
    exact ⟨D,Nat.le_of_lt_succ few,disconnected⟩
  have exclude := OddRamp83HeadTripleGraph.no_three_components (by omega : 27≤m) triples absence H headH
  obtain ⟨cut⟩ := OddRamp83HeadSeparator.minimum_cut large H exclude robust disconnectedH
  obtain ⟨links⟩ := OddRamp83HeadSeparator.two_links large H robust cut
  exact absence (OddRamp83HeadTwoGraph.cycle large pairs absence headH cut links)

theorem annexA_from_certificates (n : Nat) (lower : 167≤n) (upper : n≤173) (odd : n%2=1)
    (pairs : OddRamp83HeadTwoNumbers.verify (n/2)=true)
    (triples : OddRamp83HeadTriple.verify (n/2)=true)
    (cuts : OddRamp83Cuts.CutCertificate (n/2))
    (three : OddRamp83LateAdvance.verify (n/2) 3=true)
    (four : OddRamp83LateAdvance.verify (n/2) 4=true)
    (five : OddRamp83LateAdvance.verify (n/2) 5=true) : AnnexA n (4*n-3) :=
  OddRamp83Ramsey.annexA_extension n lower upper odd (connected (by omega) pairs triples) cuts three four five

#print axioms connected
#print axioms annexA_from_certificates

end Erdos556External.OddRamp83HeadConnectivity
