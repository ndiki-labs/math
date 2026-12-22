module
import all Odd65Cuts
import all Odd65Head
import all Odd65HeadTripleGraph
import all Odd65HeadTwoGraph
import all Odd65SmallCut
import all Odd65Ramsey
import all Odd65HeadSeparator

/-! Christian Hissibini, private. Exclude every head separator in the
actual colour graph and transport connectivity on the identical vertices. -/
namespace Erdos556External.Odd65HeadConnectivity

open Erdos556 RamseyC9 SimpleGraph VariableInitialPaths
set_option autoImplicit false

theorem connected {m : Nat} (large : 65≤m)
    (pairs : Odd65HeadTwoNumbers.verify m=true)
    (triples : Odd65HeadTriple.verify m=true) :
    Odd65Ramsey.HeadConnectivity m := by
  intro colour sym c absence K head D few
  let H := Odd65Head.to_fixed_core large absence K head
  have identity : H.vertices=K.vertices := Odd65Head.vertices_preserved large absence K head
  have headH : H.vertices.length<Odd65Cuts.middle m := by
    rwa [identity]
  have bounds := Odd65Cuts.headSurplus_bounds m
  have one := Odd65SmallCut.connected_after_one large
    (by omega : 10≤Odd65Cuts.headSurplus m-1)
    (by omega : 2*(Odd65Cuts.headSurplus m-1)+1≤m) absence H
  have robust (S : Set {v : Fin (8*m+1) // v∈H.vertices}) (small : S.ncard≤1) :
      ((coreGraph H).induce Sᶜ).Connected := one S small
  by_contra disconnected
  have disconnectedH : ∃ S : Set {v : Fin (8*m+1) // v∈H.vertices},
      S.ncard≤29 ∧ ¬((coreGraph H).induce Sᶜ).Connected := by
    exact ⟨D,Nat.le_of_lt_succ few,disconnected⟩
  have exclude := Odd65HeadTripleGraph.no_three_components (by omega : 2*(Odd65Cuts.headSurplus m-1)+1≤m) triples absence H headH
  obtain ⟨cut⟩ := Odd65HeadSeparator.minimum_cut large H exclude robust disconnectedH
  obtain ⟨links⟩ := Odd65HeadSeparator.two_links large H robust cut
  exact absence (Odd65HeadTwoGraph.cycle large pairs absence headH cut links)

theorem annexA_from_certificates {m : Nat} (lower : 65≤m) (upper : m≤66)
    (pairs : Odd65HeadTwoNumbers.verify m=true)
    (triples : Odd65HeadTriple.verify m=true)
    (cuts : Odd65Cuts.CutCertificate m)
 : AnnexA (2*m+1) (8*m+1) :=
  Odd65Ramsey.annexA_extension lower upper (connected lower pairs triples) cuts

#print axioms connected
#print axioms annexA_from_certificates

end Erdos556External.Odd65HeadConnectivity
