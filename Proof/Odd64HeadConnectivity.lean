module
import all Odd64Cuts
import all Odd64Head
import all Odd64HeadTripleGraph
import all Odd64HeadTwoGraph
import all Odd64SmallCut
import all Odd64Ramsey
import all Odd64HeadSeparator

/-! Christian Hissibini, private. Exclude every head separator in the
actual colour graph and transport connectivity on the identical vertices. -/
namespace Erdos556External.Odd64HeadConnectivity

open Erdos556 RamseyC9 SimpleGraph VariableInitialPaths
set_option autoImplicit false

theorem connected {m : Nat} (large : 64≤m)
    (pairs : Odd64HeadTwoNumbers.verify m=true)
    (triples : Odd64HeadTriple.verify m=true) :
    Odd64Ramsey.HeadConnectivity m := by
  intro colour sym c absence K head D few
  let H := Odd64Head.to_fixed_core large absence K head
  have identity : H.vertices=K.vertices := Odd64Head.vertices_preserved large absence K head
  have headH : H.vertices.length<Odd64Cuts.middle m := by
    rwa [identity]
  have bounds := Odd64Cuts.headSurplus_bounds m
  have one := Odd64SmallCut.connected_after_one large
    (by omega : 10≤Odd64Cuts.headSurplus m-1)
    (by omega : 2*(Odd64Cuts.headSurplus m-1)+1≤m) absence H
  have robust (S : Set {v : Fin (8*m+1) // v∈H.vertices}) (small : S.ncard≤1) :
      ((coreGraph H).induce Sᶜ).Connected := one S small
  by_contra disconnected
  have disconnectedH : ∃ S : Set {v : Fin (8*m+1) // v∈H.vertices},
      S.ncard≤29 ∧ ¬((coreGraph H).induce Sᶜ).Connected := by
    exact ⟨D,Nat.le_of_lt_succ few,disconnected⟩
  have exclude := Odd64HeadTripleGraph.no_three_components (by omega : 2*(Odd64Cuts.headSurplus m-1)+1≤m) triples absence H headH
  obtain ⟨cut⟩ := Odd64HeadSeparator.minimum_cut large H exclude robust disconnectedH
  obtain ⟨links⟩ := Odd64HeadSeparator.two_links large H robust cut
  exact absence (Odd64HeadTwoGraph.cycle large pairs absence headH cut links)

theorem annexA_from_certificates {m : Nat} (lower : 64≤m) (upper : m≤64)
    (pairs : Odd64HeadTwoNumbers.verify m=true)
    (triples : Odd64HeadTriple.verify m=true)
    (cuts : Odd64Cuts.CutCertificate m)
 : AnnexA (2*m+1) (8*m+1) :=
  Odd64Ramsey.annexA_extension lower upper (connected lower pairs triples) cuts

#print axioms connected
#print axioms annexA_from_certificates

end Erdos556External.Odd64HeadConnectivity
