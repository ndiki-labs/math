module
import all Odd70Cuts
import all Odd70Head
import all Odd70HeadTripleGraph
import all Odd70HeadTwoGraph
import all Odd70SmallCut
import all Odd70Ramsey
import all Odd70HeadSeparator

/-! Christian Hissibini, private. Exclude every head separator in the
actual colour graph and transport connectivity on the identical vertices. -/
namespace Erdos556External.Odd70HeadConnectivity

open Erdos556 RamseyC9 SimpleGraph VariableInitialPaths
set_option autoImplicit false

theorem connected {m : Nat} (large : 70≤m)
    (pairs : Odd70HeadTwoNumbers.verify m=true)
    (triples : Odd70HeadTriple.verify m=true) :
    Odd70Ramsey.HeadConnectivity m := by
  intro colour sym c absence K head D few
  let H := Odd70Head.to_fixed_core large absence K head
  have identity : H.vertices=K.vertices := Odd70Head.vertices_preserved large absence K head
  have headH : H.vertices.length<Odd70Cuts.middle m := by
    rwa [identity]
  have bounds := Odd70Cuts.headSurplus_bounds m
  have one := Odd70SmallCut.connected_after_one large
    (by omega : 10≤Odd70Cuts.headSurplus m-1)
    (by omega : 2*(Odd70Cuts.headSurplus m-1)+1≤m) absence H
  have robust (S : Set {v : Fin (8*m+1) // v∈H.vertices}) (small : S.ncard≤1) :
      ((coreGraph H).induce Sᶜ).Connected := one S small
  by_contra disconnected
  have disconnectedH : ∃ S : Set {v : Fin (8*m+1) // v∈H.vertices},
      S.ncard≤29 ∧ ¬((coreGraph H).induce Sᶜ).Connected := by
    exact ⟨D,Nat.le_of_lt_succ few,disconnected⟩
  have exclude := Odd70HeadTripleGraph.no_three_components (by omega : 2*(Odd70Cuts.headSurplus m-1)+1≤m) triples absence H headH
  obtain ⟨cut⟩ := Odd70HeadSeparator.minimum_cut large H exclude robust disconnectedH
  obtain ⟨links⟩ := Odd70HeadSeparator.two_links large H robust cut
  exact absence (Odd70HeadTwoGraph.cycle large pairs absence headH cut links)

theorem annexA_from_certificates {m : Nat} (lower : 70≤m) (upper : m≤71)
    (pairs : Odd70HeadTwoNumbers.verify m=true)
    (triples : Odd70HeadTriple.verify m=true)
    (cuts : Odd70Cuts.CutCertificate m)
 : AnnexA (2*m+1) (8*m+1) :=
  Odd70Ramsey.annexA_extension lower upper (connected lower pairs triples) cuts

#print axioms connected
#print axioms annexA_from_certificates

end Erdos556External.Odd70HeadConnectivity
