module
import all C13ColourOrder49OnlyModerate
import all C13Order49SixCut

/-! The two pentagons in the actual order-49 block have a cut
of seven or eight edges. -/
namespace Erdos556External.C13ColourOrder49SevenOrEight

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C13TerminalChain
open C13ColourSmallCliqueReturns (Triangular)
open C13ColourSmallCliqueProfileFrontier (Survives)
open C13ColourBlockFrontier (booleanView)
open C13BipartiteBlock (StableCap)
open C13ColourAfterOrder49Defects (TerminalProfiles)
open C13ColourOrder49OneHeptagonFrontier (OneHeptagonTerminal)
open C13BipartiteDefects (side size_sum)
open C13RimCutContacts (count)
open C13PentagonPartitionBudget (block)
open scoped Classical
open C12ShortCircumference (relation)
set_option autoImplicit false
set_option maxHeartbeats 0

open C13ColourOrder49PureTwoFrontier (TwoPentagonsTerminal)
open C13Order49PureTwoEnvelope (upper)

noncomputable local instance : Fintype (Option (Fin 2)) :=
  C13PentagonPartitionBudget.optionFintype

def Surviving {n : Nat} {G : Graph n} (T : TwoPentagonsTerminal G) : Prop :=
  C13ColourOrder49OnlyModerate.Surviving T ∧
  let W := T.terminal.terminal.witness.witness.witness
  ∀ P : Fin 2→Rim G 5,
    (∀ {i j},i≠j→Disjoint (Set.range (P i).vertices) (Set.range (P j).vertices)) →
    (∀ i,Disjoint (Set.range (P i).vertices) (Set.range W.label)) →
    (Finset.univ : Finset (Option (Fin 2))).biUnion (block P W.label)=Finset.univ →
    7≤count (P 0) (P 1) ∧ count (P 0) (P 1)≤8

private theorem initial_short {n m : Nat} {G : Graph n} {L : Fin m ↪ Fin n} {suffix : List Nat}
    (chain : Chain G m L (5::suffix)) : MissingShorterOdd G 5 := by
  cases chain
  assumption

private theorem surviving {n : Nat} {G : Graph n} (T : TwoPentagonsTerminal G)
    (order : n=49) (dense : 392≤G.edgeCount) (avoid : ¬G.ContainsCycle 13)
    (prior : C13ColourOrder49OnlyModerate.Surviving T) : Surviving T := by
  classical
  subst n
  refine ⟨prior,?_⟩
  intro W P apart clean cover
  refine ⟨?_,(prior.2 P @apart clean cover).2⟩
  have enough := (prior.2 P @apart clean cover).1
  by_contra! limit
  have cut : count (P 0) (P 1)=6 := by omega
  have chain : Chain G W.frame.left W.label [5,5] := T.sequence ▸ W.chain
  have sizes := C13TerminalCharges.Chain.size chain
  change 49=W.frame.left+10 at sizes
  have countSides := size_sum W.part W.c
  have sorted := W.sorted
  have maxSide := W.largest
  have a : (side W.part W.c).card=19 := by omega
  have b : (side W.part (!W.c)).card=20 := by omega
  have short := initial_short chain
  have hi := prior.1.1.1.1.2 P @apart clean cover
  change 380-(G.induced W.label W.label.injective).edgeCount≤upper (count (P 0) (P 1)) at hi
  rw [cut] at hi
  have lo := prior.1.1.1.1.1
  change 52≤380-(G.induced W.label W.label.injective).edgeCount at lo
  have bound := C13Order49SixCut.excludes G W.label chain short avoid
    W.part W.c W.proper a b P @apart clean cover cut lo (by norm_num [upper] at hi; omega)
  omega

theorem reduce (colour : Erdos556.EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (avoid : ¬Erdos556.MonochromaticCycle 13 colour) : ∃ (c : Fin 3),
      let H := RamseyC9.colourGraph colour symm c
      ∃ D : C13PathBlockDecomposition.Blocks H,∃ B : RamseyC9.VertexSubset 49,
      B∈D.decomposition.blocks ∧ 48≤B.order ∧
      let G := booleanView (H.induced B.vertex)
      C13OddRimBudget.manuscriptFloor B.order≤G.edgeCount ∧
      (relation G).IsTwoConnected ∧ ¬G.ContainsCycle 13 ∧ StableCap (relation G) 20 ∧
      (¬∃ f : Fin 6 ↪ Fin B.order,∀ i j,i≠j→G.adj (f i) (f j)=true) ∧
      ((∃ T : Triangular G,Nonempty (Survives T) ∧
        (B.order=48→(T.a=0→T.route.length≤16) ∧
          (T.a=1→T.route.length≤16) ∧ (T.a=2→T.route.length≤17)) ∧
        (B.order=49→(T.a=1→T.route.length≤18) ∧ (T.a=2→T.route.length≤19))) ∨
        (B.order=49 ∧ ∃ T : TwoPentagonsTerminal G, Surviving T)) := by
  obtain ⟨c,D,B,member,lower,floor,two,noCycle,noStable,noSix,paths⟩ :=
    C13ColourOrder49OnlyModerate.reduce colour symm avoid
  refine ⟨c,D,B,member,lower,floor,two,noCycle,noStable,noSix,?_⟩
  rcases paths with triangle|⟨order,T,prior⟩
  · exact .inl triangle
  have bound : C13OddRimBudget.manuscriptFloor B.order=392 := by rw [order];decide
  exact .inr ⟨order,T,surviving T order (bound ▸ floor) noCycle prior⟩

#print axioms reduce
end Erdos556External.C13ColourOrder49SevenOrEight
