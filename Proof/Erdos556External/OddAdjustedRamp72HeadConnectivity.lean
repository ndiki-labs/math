module
import all Erdos556External.OddAdjustedRamp72Cuts
import all Erdos556External.OddAdjustedRamp72Head
import all Erdos556External.OddAdjustedRamp72HeadTripleGraph
import all Erdos556External.OddAdjustedRamp72HeadTwoGraph
import all Erdos556External.OddSharedRamp72SmallCut
import all Erdos556External.OddAdjustedRamp72Ramsey

/-! Christian Hissibini, private. Exclude every head separator in the
actual colour graph and transport connectivity on the identical vertices. -/
namespace Erdos556External.OddAdjustedRamp72HeadConnectivity

open Erdos556 RamseyC9 SimpleGraph VariableInitialPaths
set_option autoImplicit false

theorem connected {m : Nat} (large : 72≤m)
    (pairs : OddAdjustedRamp72HeadTwoNumbers.verify m=true)
    (triples : OddAdjustedRamp72HeadTriple.verify m=true) :
    OddAdjustedRamp72Ramsey.HeadConnectivity m := by
  intro colour sym c absence K head D few
  let H := OddAdjustedRamp72Head.to_fixed_core large absence K head
  have identity : H.vertices=K.vertices := OddAdjustedRamp72Head.vertices_preserved large absence K head
  have headH : H.vertices.length<4*m+4 := by
    rw [identity]
    unfold OddAdjustedRamp72Cuts.middle at head
    split at head <;> omega
  have bounds := OddAdjustedRamp72Cuts.headSurplus_bounds m
  have one := OddSharedRamp72SmallCut.connected_after_one large
    (by omega : 10≤OddAdjustedRamp72Cuts.headSurplus m-1)
    (by omega : 2*(OddAdjustedRamp72Cuts.headSurplus m-1)+1≤m) absence H
  have robust (S : Set {v : Fin (8*m+1) // v∈H.vertices}) (small : S.ncard≤1) :
      ((coreGraph H).induce Sᶜ).Connected := one S small
  by_contra disconnected
  have disconnectedH : ∃ S : Set {v : Fin (8*m+1) // v∈H.vertices},
      S.ncard≤29 ∧ ¬((coreGraph H).induce Sᶜ).Connected := by
    exact ⟨D,Nat.le_of_lt_succ few,disconnected⟩
  have exclude := OddAdjustedRamp72HeadTripleGraph.no_three_components (by omega : 2*(OddAdjustedRamp72Cuts.headSurplus m-1)+1≤m) triples absence H headH
  obtain ⟨cut⟩ := OddSharedRamp72HeadSeparator.minimum_cut large H exclude robust disconnectedH
  obtain ⟨links⟩ := OddSharedRamp72HeadSeparator.two_links large H robust cut
  exact absence (OddAdjustedRamp72HeadTwoGraph.cycle large pairs absence headH cut links)

theorem annexA_from_certificates {m : Nat} (lower : 72≤m) (upper : m≤74)
    (pairs : OddAdjustedRamp72HeadTwoNumbers.verify m=true)
    (triples : OddAdjustedRamp72HeadTriple.verify m=true)
    (cuts : OddAdjustedRamp72Cuts.CutCertificate m)
    (three : OddShortRamp72LateAdvance.verify m 3=true)
    (four : OddShortRamp72LateAdvance.verify m 4=true) : AnnexA (2*m+1) (8*m+1) :=
  OddAdjustedRamp72Ramsey.annexA_extension lower upper (connected lower pairs triples) cuts three four

#print axioms connected
#print axioms annexA_from_certificates

end Erdos556External.OddAdjustedRamp72HeadConnectivity
