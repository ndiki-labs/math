module
import all C13ColourOrder49PureTwoBounds
import all C13Order49WeakCutLow
import all C13Order49SingleCutHigh

/-! A weak cut between the remaining two pentagons is empty,
and its bipartite remainder has at least sixty defects. -/
namespace Erdos556External.C13ColourOrder49NoSingleCut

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
  C13ColourOrder49PureTwoBounds.Surviving T ∧
  let W := T.terminal.terminal.witness.witness.witness
  ∀ P : Fin 2→Rim G 5,
    (∀ {i j},i≠j→Disjoint (Set.range (P i).vertices) (Set.range (P j).vertices)) →
    (∀ i,Disjoint (Set.range (P i).vertices) (Set.range W.label)) →
    (Finset.univ : Finset (Option (Fin 2))).biUnion (block P W.label)=Finset.univ →
    6≤count (P 0) (P 1) ∨
      (count (P 0) (P 1)=0 ∧ 60≤380-(G.induced W.label W.label.injective).edgeCount)

private theorem initial_short {n m : Nat} {G : Graph n} {L : Fin m ↪ Fin n} {suffix : List Nat}
    (chain : Chain G m L (5::suffix)) : MissingShorterOdd G 5 := by
  cases chain
  assumption

private theorem surviving {n : Nat} {G : Graph n} (T : TwoPentagonsTerminal G)
    (order : n=49) (dense : 392≤G.edgeCount) (avoid : ¬G.ContainsCycle 13)
    (stable : StableCap (relation G) 20) (prior : C13ColourOrder49PureTwoBounds.Surviving T) :
    Surviving T := by
  classical
  subst n
  refine ⟨prior,?_⟩
  intro W P apart clean cover
  obtain weak|strong := prior.2 P @apart clean cover
  · right
    have chain : Chain G W.frame.left W.label [5,5] := T.sequence ▸ W.chain
    have sizes := C13TerminalCharges.Chain.size chain
    change 49=W.frame.left+10 at sizes
    have countSides := size_sum W.part W.c
    have sorted := W.sorted
    have maxSide := W.largest
    have a : (side W.part W.c).card=19 := by omega
    have b : (side W.part (!W.c)).card=20 := by omega
    have lo := prior.1.1
    have hi := prior.1.2 P @apart clean cover
    change 52≤380-(G.induced W.label W.label.injective).edgeCount at lo
    change 380-(G.induced W.label W.label.injective).edgeCount≤upper (count (P 0) (P 1)) at hi
    have atLeast : 60≤380-(G.induced W.label W.label.injective).edgeCount := by
      by_contra! small
      have impossible := C13Order49WeakCutLow.excludes G W.label chain (initial_short chain) avoid
        W.part W.c W.proper a b P @apart clean cover weak lo (by omega) stable
      omega
    refine ⟨?_ , atLeast⟩
    by_contra! nonzero
    have one : count (P 0) (P 1)=1 := by omega
    rw [one] at hi
    have high : upper 1=115 := by decide +kernel
    rw [high] at hi
    have impossible := C13Order49SingleCutHigh.excludes G W.label (initial_short chain) avoid
      W.part W.c W.proper a b P @apart clean cover one atLeast hi
    omega
  exact .inl strong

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
    C13ColourOrder49PureTwoBounds.reduce colour symm avoid
  refine ⟨c,D,B,member,lower,floor,two,noCycle,noStable,noSix,?_⟩
  rcases paths with triangle|⟨order,T,prior⟩
  · exact .inl triangle
  have bound : C13OddRimBudget.manuscriptFloor B.order=392 := by rw [order];decide
  exact .inr ⟨order,T,surviving T order (bound ▸ floor) noCycle noStable prior⟩

#print axioms reduce
end Erdos556External.C13ColourOrder49NoSingleCut
