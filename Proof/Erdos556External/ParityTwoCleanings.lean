module
import all Erdos556External.LowOppositeClique
import all Erdos556External.UniformAttachedReturn

/-! Private #556, Christian Hissibini.
r85 IMPAIRS-QUATRE-RESERVOIRS-CODEGRES-COMMUNS.md lines 43--54.
Both absences of two disjoint attachments are derived by constructing
the real alternating returns. Both star cleanings are performed, and
the final red cycle is constructed. Recruiting X,Z,W' and their sizes
from the cleaned frame is a separate upstream obligation.
-/
namespace Erdos556External.ParityTwoCleanings

open Erdos556 CommonNeighbourPools

theorem common_of_complete {N : Nat} (vertices : List (Fin N))
    (colour : EdgeColouring N) (c : Fin 3) (u v : Fin N)
    (uAll : ∀ x ∈ vertices,colour u x=c) (vAll : ∀ x ∈ vertices,colour v x=c) :
    common vertices colour c u v=vertices := by
  apply List.filter_eq_self.mpr
  intro x hx
  simp only [uAll x hx,vAll x hx,decide_true,Bool.and_self]

theorem cycle_of_two_cleanings {N m : Nat} (two : 2 ≤ m)
    (anchors witnesses X Z : List (Fin N))
    (anchorsDistinct : anchors.Nodup) (witnessesDistinct : witnesses.Nodup)
    (xDistinct : X.Nodup) (zDistinct : Z.Nodup)
    (enoughWitnesses : m ≤ witnesses.length)
    (enoughX : m+1 ≤ X.length) (enoughZ : m+3 ≤ Z.length)
    (xSubset : X ⊆ anchors)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3)
    (witnessesOutside : ∀ w ∈ witnesses,∀ a ∈ anchors,w ≠ a)
    (zOutsideWitnesses : ∀ z ∈ Z,∀ w ∈ witnesses,z ≠ w)
    (zOutsideAnchors : ∀ z ∈ Z,∀ a ∈ anchors,z ≠ a)
    (redCodegree : ∀ u ∈ witnesses,∀ v ∈ witnesses,u ≠ v →
      m-1 ≤ (common anchors colour red u v).length)
    (xGreen : ∀ u ∈ X,∀ v ∈ X,u ≠ v → colour u v=green)
    (zRed : ∀ u ∈ Z,∀ v ∈ Z,u ≠ v → colour u v=red)
    (zwPalette : ∀ z ∈ Z,∀ w ∈ witnesses,colour z w=red ∨ colour z w=green)
    (xzPalette : ∀ x ∈ X,∀ z ∈ Z,colour x z=red ∨ colour x z=green) :
    MonochromaticCycle (2*m+1) colour := by
  classical
  apply Classical.byContradiction
  intro cycleFree
  have noRedMatching := UniformAttachedReturn.no_disjoint_attachments two
    anchors witnesses Z anchorsDistinct witnessesDistinct enoughWitnesses
    colour symmetric red witnessesOutside redCodegree zRed
    zOutsideWitnesses zOutsideAnchors cycleFree
  obtain ⟨Z1,W1,z1Distinct,w1Distinct,z1Subset,w1Subset,z1Loss,w1Loss,firstLoss,allGreen⟩ :=
    CutStarCleaning.clean_bicoloured_cut Z witnesses zDistinct witnessesDistinct
      colour red green zwPalette noRedMatching
  have w1Enough : m-1 ≤ W1.length := by omega
  have z1Enough : m ≤ Z1.length := by omega
  have greenCodegree : ∀ u ∈ Z1,∀ v ∈ Z1,u ≠ v →
      m-1 ≤ (common W1 colour green u v).length := by
    intro u hu v hv _
    rw [common_of_complete W1 colour green u v (allGreen u hu) (allGreen v hv)]
    exact w1Enough
  have z1OutsideW1 : ∀ z ∈ Z1,∀ w ∈ W1,z ≠ w := by
    intro z hz w hw
    exact zOutsideWitnesses z (z1Subset hz) w (w1Subset hw)
  have xOutsideZ1 : ∀ x ∈ X,∀ z ∈ Z1,x ≠ z := by
    intro x hx z hz
    exact (zOutsideAnchors z (z1Subset hz) x (xSubset hx)).symm
  have xOutsideW1 : ∀ x ∈ X,∀ w ∈ W1,x ≠ w := by
    intro x hx w hw
    exact (witnessesOutside w (w1Subset hw) x (xSubset hx)).symm
  have noGreenMatching := UniformAttachedReturn.no_disjoint_attachments two
    W1 Z1 X w1Distinct z1Distinct z1Enough colour symmetric green z1OutsideW1
    greenCodegree xGreen xOutsideZ1 xOutsideW1 cycleFree
  have secondPalette : ∀ x ∈ X,∀ z ∈ Z1,colour x z=green ∨ colour x z=red := by
    intro x hx z hz
    exact (xzPalette x hx z (z1Subset hz)).symm
  obtain ⟨X2,Z2,x2Distinct,z2Distinct,x2Subset,z2Subset,x2Loss,z2Loss,secondLoss,allRed⟩ :=
    CutStarCleaning.clean_bicoloured_cut X Z1 xDistinct z1Distinct
      colour green red secondPalette noGreenMatching
  have x2Enough : m ≤ X2.length := by omega
  have z2Enough : m+1 ≤ Z2.length := by omega
  let u : Fin N := Z2[0]'(by omega)
  let v : Fin N := Z2[1]'(by omega)
  have uIn : u ∈ Z2 := List.getElem_mem _
  have vIn : v ∈ Z2 := List.getElem_mem _
  have different : u ≠ v := by
    intro equal
    have indices := z2Distinct.eq_of_getElem_eq (by omega) (by omega) equal
    omega
  apply cycleFree
  apply UniformAlternating.cycle_from_internal_edge (by omega) X2 Z2
    x2Distinct z2Distinct z2Enough colour symmetric red ?_ ?_ u v uIn vIn different ?_
  · intro z hz x hx
    exact zOutsideAnchors z (z1Subset (z2Subset hz)) x (xSubset (x2Subset hx))
  · intro a ha b hb _
    rw [common_of_complete X2 colour red a b
      (fun x hx => (symmetric a x).trans (allRed x hx a ha))
      (fun x hx => (symmetric b x).trans (allRed x hx b hb))]
    exact x2Enough
  · exact zRed u (z1Subset (z2Subset uIn)) v (z1Subset (z2Subset vIn)) different

#check common_of_complete
#print axioms common_of_complete
#check cycle_of_two_cleanings
#print axioms cycle_of_two_cleanings

end Erdos556External.ParityTwoCleanings
