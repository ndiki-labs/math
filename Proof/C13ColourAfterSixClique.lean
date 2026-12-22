module
import all C13SixLastMarks
import all C13SixPhysicalProfile

/-! Christian Hissibini, private. Exclude the six-clique in the dense
block of an actual three-colouring with no monochromatic thirteen-cycle. -/
namespace Erdos556External.C13ColourAfterSixClique

open RamseyC12 C12CliqueExteriorPaths C13ColourBlockFrontier C13ColourPentagonFrontier C13CliqueRestrictedEar
open C12ShortCircumference (relation)
open C13BipartiteBlock (StableCap)
open C12RostaFrame (Rim)
set_option autoImplicit false

theorem reduce (colour : Erdos556.EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (avoid : ¬Erdos556.MonochromaticCycle 13 colour) : ∃ (c : Fin 3),
      let H := RamseyC9.colourGraph colour symm c
      ∃ D : C13PathBlockDecomposition.Blocks H,∃ B : RamseyC9.VertexSubset 49,
      B∈D.decomposition.blocks ∧ 38≤B.order ∧
      let G := booleanView (H.induced B.vertex)
      C13OddRimBudget.manuscriptFloor B.order≤G.edgeCount ∧
      (relation G).IsTwoConnected ∧ ¬G.ContainsCycle 13 ∧ StableCap (relation G) 20 ∧
      (¬∃ f : Fin 6 ↪ Fin B.order,∀ i j,i≠j→G.adj (f i) (f j)=true) ∧
      (Nonempty (Rim G 3) ∨ (B.order=49 ∧ Nonempty (Terminal G))) := by
  obtain ⟨c,D,B,member,lower,floor,two,noCycle,stable,noSeven,returns,shape⟩ :=
    C13ColourSixMarkedFourToSevenFrontier.reduce colour symm avoid
  refine ⟨c,D,B,member,lower,floor,two,noCycle,stable,?_,shape⟩
  rintro ⟨f,clique⟩
  obtain ⟨order,M,len,cap,marks,contacts,low,_,_⟩ := returns f clique
  let G := booleanView ((RamseyC9.colourGraph colour symm c).induced B.vertex)
  let W := (C13CliqueNineShortBudget.cliqueSet f)ᶜ\C13CliqueSixLongRows.pathSet M
  let H := C13CliqueSixLongBudget.marked G f W
  let L := W\H
  have long : 11≤M.length := by omega
  have brief : M.length≤12 := by omega
  obtain ⟨width,out,off,t,chord,billed⟩ := C13SixLiveBudget.accounts _ floor noCycle f clique noSeven M len order
  have widthW : W.card=31 := width
  have sub : H⊆W := Finset.filter_subset _ _
  have lSize : L.card=31-H.card := by
    rw [←widthW]
    exact Finset.card_sdiff_of_subset sub
  change H.card≤7 at low
  change 4≤H.card at marks
  obtain ⟨P,pLight,pCut⟩ := C13SixPhysicalProfile.extract M long brief W width out off noCycle noSeven t chord
    cap.2.2 contacts marks (by change H.card≤21;omega) billed
  change P.eL=G.edgeCountIn L.toList at pLight
  change P.cut=C13PartitionEdgeLedger.directed G H L at pCut
  apply C13SixLastMarks.closes P low
  intro target lo hFit targetFit dense
  rw [←lSize,pLight] at dense
  have allocation : C13SixLightLargeBlock.budget (target-1) (L.card-1)<G.edgeCountIn L.toList :=
    (le_max_left _ _).trans_lt dense
  have short : C13SixDensePathShortcuts.threshold L.card<G.edgeCountIn L.toList :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt dense
  have room : 3*L.card+L.card*(L.card-target)<G.edgeCountIn L.toList :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt dense
  have bound := C13SixLargeLightCut.paid M long W (by omega) out noCycle noSeven target lo
    (by change L.card≤27;omega) (lSize.symm ▸ targetFit) (by change 1≤H.card;omega) hFit allocation short room
  rw [pCut,←lSize]
  exact bound

#check reduce
#print axioms reduce
end Erdos556External.C13ColourAfterSixClique

