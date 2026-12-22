module
import all Erdos556External.Odd153RampCuts
import all Erdos556External.Odd153RampHead
import all Erdos556External.Odd153RampHeadTripleGraph
import all Erdos556External.Odd153RampHeadTwoGraph
import all Erdos556External.OddRamp76SmallCut
import all Erdos556External.Odd153RampRamsey

/-! Christian Hissibini, private. Exclude every head separator in the
actual colour graph and transport connectivity on the identical vertices. -/
namespace Erdos556External.Odd153RampHeadConnectivity

open Erdos556 RamseyC9 SimpleGraph VariableInitialPaths
set_option autoImplicit false

theorem connected {m : Nat} (large : 76≤m)
    (pairs : Odd153RampHeadTwoNumbers.verify m=true)
    (triples : Odd153RampHeadTriple.verify m=true) :
    Odd153RampRamsey.HeadConnectivity m := by
  intro colour sym c absence K head D few
  let H := Odd153RampHead.to_fixed_core large absence K head
  have identity : H.vertices=K.vertices := Odd153RampHead.vertices_preserved large absence K head
  have headH : H.vertices.length<4*m+4 := by
    rw [identity]
    exact head
  have bounds := Odd153RampCuts.headSurplus_bounds m
  have one := OddRamp76SmallCut.connected_after_one large
    (by omega : 10≤Odd153RampCuts.headSurplus m-1)
    (by omega : 2*(Odd153RampCuts.headSurplus m-1)+1≤m) absence H
  have robust (S : Set {v : Fin (8*m+1) // v∈H.vertices}) (small : S.ncard≤1) :
      ((coreGraph H).induce Sᶜ).Connected := one S small
  by_contra disconnected
  have disconnectedH : ∃ S : Set {v : Fin (8*m+1) // v∈H.vertices},
      S.ncard≤29 ∧ ¬((coreGraph H).induce Sᶜ).Connected := by
    exact ⟨D,Nat.le_of_lt_succ few,disconnected⟩
  have exclude := Odd153RampHeadTripleGraph.no_three_components (by omega : 2*(Odd153RampCuts.headSurplus m-1)+1≤m) triples absence H headH
  obtain ⟨cut⟩ := OddRamp76HeadSeparator.minimum_cut large H exclude robust disconnectedH
  obtain ⟨links⟩ := OddRamp76HeadSeparator.two_links large H robust cut
  exact absence (Odd153RampHeadTwoGraph.cycle large pairs absence headH cut links)

theorem annexA_from_certificates
    (pairs : Odd153RampHeadTwoNumbers.verify 76=true)
    (triples : Odd153RampHeadTriple.verify 76=true)
    (cuts : Odd153RampCuts.CutCertificate 76)
    (three : Odd153RampLateAdvance.verify 76 3=true)
    (four : Odd153RampLateAdvance.verify 76 4=true) : AnnexA 153 609 :=
  Odd153RampRamsey.annexA_extension (connected (by decide) pairs triples) cuts three four

#print axioms connected
#print axioms annexA_from_certificates

end Erdos556External.Odd153RampHeadConnectivity
