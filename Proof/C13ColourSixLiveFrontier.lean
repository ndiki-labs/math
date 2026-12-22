module
import all C13SixThreeMarks
import all C13ColourSixThreeDeletionFrontier

/-! Christian Hissibini, private. The actual thirty-one-vertex
exterior of a six-clique has at least four vertices with multiple attachments. -/
namespace Erdos556External.C13ColourSixLiveFrontier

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
      (¬∃ f : Fin 7 ↪ Fin B.order,∀ i j,i≠j→G.adj (f i) (f j)=true) ∧
      (∀ (f : Fin 6 ↪ Fin B.order) (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true),
        B.order=49 ∧ ∃ M : Shortest G f 6,M.length=11 ∧
          let W := (C13CliqueNineShortBudget.cliqueSet f)ᶜ\C13CliqueSixLongRows.pathSet M
          C13SixThreeDeletionBudget.ThreeDeletionBounds G W ∧
          4≤(C13CliqueSixLongBudget.marked G f W).card ∧
          (28≤(C13SixActiveChain.live G (f:=f) W).card → G.edgeCountIn W.toList≤208)) ∧
      (Nonempty (Rim G 3) ∨ (B.order=49 ∧ Nonempty (Terminal G))) := by
  obtain ⟨c,D,B,member,lower,floor,two,noCycle,stable,noSeven,returns,shape⟩ :=
    C13ColourSixThreeDeletionFrontier.reduce colour symm avoid
  refine ⟨c,D,B,member,lower,floor,two,noCycle,stable,noSeven,?_,shape⟩
  intro f clique
  obtain ⟨order,M,len,cap⟩ := returns f clique
  have long : 11≤M.length := by omega
  have brief : M.length≤12 := by omega
  obtain ⟨positive,capacity⟩ := C13SixLiveBudget.marked_exists _ floor noCycle f clique noSeven M len order cap.2.2
  obtain ⟨width,out,off,t,chord,billed⟩ := C13SixLiveBudget.accounts _ floor noCycle f clique noSeven M len order
  refine ⟨order,M,len,cap,?_,capacity⟩
  let G := booleanView ((RamseyC9.colourGraph colour symm c).induced B.vertex)
  let W := (C13CliqueNineShortBudget.cliqueSet f)ᶜ\C13CliqueSixLongRows.pathSet M
  change 4≤(C13CliqueSixLongBudget.marked G f W).card
  by_contra! few
  by_cases three : (C13CliqueSixLongBudget.marked G f W).card=3
  · exact C13SixThreeMarks.excludes M long brief W width out off noCycle noSeven t chord cap.2.2 billed three
  have small : (C13CliqueSixLongBudget.marked G f W).card≤2 := by omega
  exact C13SixSmallMarks.excludes M long brief W width out off noCycle t chord cap billed positive small

#check reduce
#print axioms reduce
end Erdos556External.C13ColourSixLiveFrontier
