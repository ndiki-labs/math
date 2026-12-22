module
import all C13SixThirtyProfiles
import all C13ColourSixExteriorFrontier

/-! Christian Hissibini, private. A thirty-vertex exterior rooted
in the real colour block can only have the surviving chord
and marked-set profiles, and it has at most 211 edges. -/
namespace Erdos556External.C13ColourSixThirtyFrontier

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
      (relation G).IsTwoConnected ∧ ∃ noCycle : ¬G.ContainsCycle 13, StableCap (relation G) 20 ∧
      (¬∃ f : Fin 7 ↪ Fin B.order,∀ i j,i≠j→G.adj (f i) (f j)=true) ∧
      (∀ (f : Fin 6 ↪ Fin B.order) (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true),
        48≤B.order ∧ ∃ M : Shortest G f 6,11≤M.length ∧ M.length≤B.order-37 ∧
          (M.length=B.order-37→
            let W := (C13CliqueNineShortBudget.cliqueSet f)ᶜ\C13CliqueSixLongRows.pathSet M
            let h := (C13CliqueSixLongBudget.marked G f W).card
            3≤h ∧ G.edgeCountIn W.toList≤211 ∧
              ∃ t : Fin 6,C13SixThirtyProfiles.surviving t h ∧
                (t=0 ∨ ∃ a c : Fin 5,a.val+c.val+1=t.val ∧
                  C13CliqueSixChordBudget.touch M (C13CliqueSixLongGeometry.length G f clique noCycle M) a c))) ∧
      (Nonempty (Rim G 3) ∨ (B.order=49 ∧ Nonempty (Terminal G))) := by
  obtain ⟨c,D,B,member,lower,floor,two,noCycle,stable,noSeven,returns,shape⟩ :=
    C13ColourSixExteriorFrontier.reduce colour symm avoid
  refine ⟨c,D,B,member,lower,floor,two,noCycle,stable,noSeven,?_,shape⟩
  intro f clique
  obtain ⟨room,M,lo,hi,marks⟩ := returns f clique
  refine ⟨room,M,lo,hi,?_⟩
  intro full
  have few := marks full
  have width : B.order=M.length+37 := by omega
  have brief : M.length≤12 := by have := B.order_le;omega
  obtain ⟨t,actual,limited,cap⟩ := C13SixThirtyProfiles.profiles _ floor noCycle f clique noSeven M brief width few
  exact ⟨few,cap,t,limited,actual⟩

#check reduce
#print axioms reduce
end Erdos556External.C13ColourSixThirtyFrontier
