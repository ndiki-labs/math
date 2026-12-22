module
import all Odd67Cuts
import all Odd67Head
import all Odd67HeadTripleGraph
import all Odd67HeadTwoGraph
import all Odd67SmallCut
import all Odd67Ramsey
import all Odd67HeadSeparator

/-! Christian Hissibini, private. Exclude every head separator in the
actual colour graph and transport connectivity on the identical vertices. -/
namespace Erdos556External.Odd67HeadConnectivity

open Erdos556 RamseyC9 SimpleGraph VariableInitialPaths
set_option autoImplicit false

theorem connected {m : Nat} (large : 67≤m)
    (pairs : Odd67HeadTwoNumbers.verify m=true)
    (triples : Odd67HeadTriple.verify m=true) :
    Odd67Ramsey.HeadConnectivity m := by
  intro colour sym c absence K head D few
  let H := Odd67Head.to_fixed_core large absence K head
  have identity : H.vertices=K.vertices := Odd67Head.vertices_preserved large absence K head
  have headH : H.vertices.length<Odd67Cuts.middle m := by
    rwa [identity]
  have bounds := Odd67Cuts.headSurplus_bounds m
  have one := Odd67SmallCut.connected_after_one large
    (by omega : 10≤Odd67Cuts.headSurplus m-1)
    (by omega : 2*(Odd67Cuts.headSurplus m-1)+1≤m) absence H
  have robust (S : Set {v : Fin (8*m+1) // v∈H.vertices}) (small : S.ncard≤1) :
      ((coreGraph H).induce Sᶜ).Connected := one S small
  by_contra disconnected
  have disconnectedH : ∃ S : Set {v : Fin (8*m+1) // v∈H.vertices},
      S.ncard≤29 ∧ ¬((coreGraph H).induce Sᶜ).Connected := by
    exact ⟨D,Nat.le_of_lt_succ few,disconnected⟩
  have exclude := Odd67HeadTripleGraph.no_three_components (by omega : 2*(Odd67Cuts.headSurplus m-1)+1≤m) triples absence H headH
  obtain ⟨cut⟩ := Odd67HeadSeparator.minimum_cut large H exclude robust disconnectedH
  obtain ⟨links⟩ := Odd67HeadSeparator.two_links large H robust cut
  exact absence (Odd67HeadTwoGraph.cycle large pairs absence headH cut links)

theorem annexA_from_certificates {m : Nat} (lower : 67≤m) (upper : m≤69)
    (pairs : Odd67HeadTwoNumbers.verify m=true)
    (triples : Odd67HeadTriple.verify m=true)
    (cuts : Odd67Cuts.CutCertificate m)
 : AnnexA (2*m+1) (8*m+1) :=
  Odd67Ramsey.annexA_extension lower upper (connected lower pairs triples) cuts

#print axioms connected
#print axioms annexA_from_certificates

end Erdos556External.Odd67HeadConnectivity
