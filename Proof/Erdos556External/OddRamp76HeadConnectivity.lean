module
import all Erdos556External.OddRamp76Cuts
import all Erdos556External.OddRamp76Head
import all Erdos556External.OddRamp76HeadTripleGraph
import all Erdos556External.OddRamp76HeadTwoGraph
import all Erdos556External.OddRamp76SmallCut
import all Erdos556External.OddRamp76Ramsey

/-! Christian Hissibini, private. Exclude every head separator in the
actual colour graph and transport connectivity on the identical vertices. -/
namespace Erdos556External.OddRamp76HeadConnectivity

open Erdos556 RamseyC9 SimpleGraph VariableInitialPaths
set_option autoImplicit false

theorem connected {m : Nat} (large : 76≤m)
    (pairs : OddRamp76HeadTwoNumbers.verify m=true)
    (triples : OddRamp76HeadTriple.verify m=true) :
    OddRamp76Ramsey.HeadConnectivity m := by
  intro colour sym c absence K head D few
  let H := OddRamp76Head.to_fixed_core large absence K head
  have identity : H.vertices=K.vertices := OddRamp76Head.vertices_preserved large absence K head
  have headH : H.vertices.length<4*m+9 := by
    rw [identity]
    exact head
  have bounds := OddRamp76Cuts.headSurplus_bounds m
  have one := OddRamp76SmallCut.connected_after_one large
    (by omega : 10≤OddRamp76Cuts.headSurplus m-1)
    (by omega : 2*(OddRamp76Cuts.headSurplus m-1)+1≤m) absence H
  have robust (S : Set {v : Fin (8*m+1) // v∈H.vertices}) (small : S.ncard≤1) :
      ((coreGraph H).induce Sᶜ).Connected := one S small
  by_contra disconnected
  have disconnectedH : ∃ S : Set {v : Fin (8*m+1) // v∈H.vertices},
      S.ncard≤29 ∧ ¬((coreGraph H).induce Sᶜ).Connected := by
    exact ⟨D,Nat.le_of_lt_succ few,disconnected⟩
  have exclude := OddRamp76HeadTripleGraph.no_three_components (by omega : 2*(OddRamp76Cuts.headSurplus m-1)+1≤m) triples absence H headH
  obtain ⟨cut⟩ := OddRamp76HeadSeparator.minimum_cut large H exclude robust disconnectedH
  obtain ⟨links⟩ := OddRamp76HeadSeparator.two_links large H robust cut
  exact absence (OddRamp76HeadTwoGraph.cycle large pairs absence headH cut links)

theorem annexA_from_certificates (n : Nat) (lower : 155≤n) (upper : n≤165) (odd : n%2=1)
    (pairs : OddRamp76HeadTwoNumbers.verify (n/2)=true)
    (triples : OddRamp76HeadTriple.verify (n/2)=true)
    (cuts : OddRamp76Cuts.CutCertificate (n/2))
    (three : OddRamp76LateAdvance.verify (n/2) 3=true)
    (four : OddRamp76LateAdvance.verify (n/2) 4=true)
    (five : OddRamp76LateAdvance.verify (n/2) 5=true) : AnnexA n (4*n-3) :=
  OddRamp76Ramsey.annexA_extension n lower upper odd (connected (by omega) pairs triples) cuts three four five

#print axioms connected
#print axioms annexA_from_certificates

end Erdos556External.OddRamp76HeadConnectivity
