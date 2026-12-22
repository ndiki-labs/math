module
import all C13ColourOrder49SevenOrEight
import all C13Order49SevenOrEightThresholds
import all C13Order49UsableBand
import all C13Order49SevenGap26Charges

/-! The real colour block of order 48 or 49 must contain a triangle.
The last triangle-free profile is excluded on its actual bipartite
remainder and two pentagons. -/
namespace Erdos556External.C13ColourOrder49TriangleOnly

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C13TerminalChain
open C13ColourSmallCliqueReturns (Triangular)
open C13ColourSmallCliqueProfileFrontier (Survives)
open C13ColourBlockFrontier (booleanView)
open C13BipartiteBlock (StableCap)
open C13BipartiteDefects (side size_sum)
open C13RimCutContacts (count)
open C13PentagonPartitionBudget (block)
open C13Order47AttachmentSums (charge)
open C13ColourOrder49PureTwoFrontier (TwoPentagonsTerminal)
open C13Order49PureTwoEnvelope (upper)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

noncomputable local instance : Fintype (Option (Fin 2)) :=
  C13PentagonPartitionBudget.optionFintype

private theorem initial_short {n m : Nat} {G : Graph n} {L : Fin m ↪ Fin n} {suffix : List Nat}
    (chain : Chain G m L (5::suffix)) : MissingShorterOdd G 5 := by
  cases chain
  assumption

private theorem excludes {n : Nat} {G : Graph n} (T : TwoPentagonsTerminal G)
    (order : n=49) (dense : 392≤G.edgeCount) (avoid : ¬G.ContainsCycle 13)
    (prior : C13ColourOrder49SevenOrEight.Surviving T) : False := by
  subst n
  let W := T.terminal.terminal.witness.witness.witness
  have chain : Chain G W.frame.left W.label [5,5] := T.sequence ▸ W.chain
  have sizes := C13TerminalCharges.Chain.size chain
  change 49=W.frame.left+10 at sizes
  have m : W.frame.left=39 := by omega
  have sides := size_sum W.part W.c
  have sorted := W.sorted
  have maxSide := W.largest
  have left : (side W.part W.c).card=19 := by omega
  have right : (side W.part (!W.c)).card=20 := by omega
  have short := initial_short chain
  obtain ⟨P,apart,clean,cover⟩ := C13PentagonPartitionBudget.realize (t:=2) chain
  have ⟨cutLow,cutHigh⟩ := prior.2 P @apart clean cover
  let J := G.induced W.label W.label.injective
  let d := 380-J.edgeCount
  have lo := prior.1.1.1.1.1.1
  change 52≤d at lo
  have hi := prior.1.1.1.1.1.2 P @apart clean cover
  change d≤upper (count (P 0) (P 1)) at hi
  have pos : 0<count (P 0) (P 1) := by omega
  rw [upper,ite_eq_right (Nat.ne_of_gt pos)] at hi
  by_cases low : d≤114
  · by_cases usable : C13Order49SevenOrEightThresholds.inBand d
    · have cap := C13Order49UsableBand.excludes G W.label short avoid W.part W.c W.proper
          left right P @apart clean cover pos cutHigh usable
      omega
    · have cap := C13Order49SevenOrEightThresholds.excludes G W.label short avoid W.part W.c
        W.proper left right P @apart clean cover cutLow cutHigh lo low usable
      omega
  have enough : BipartiteComponentBudget.bound (12 : ℚ)
      ((side W.part W.c).card : ℚ) ((side W.part (!W.c)).card : ℚ) < J.edgeCount := by
    rw [left,right]
    change BipartiteComponentBudget.bound (12 : ℚ) 19 20 < (J.edgeCount : ℚ)
    have e : J.edgeCount≥258 := by dsimp only [d] at hi;omega
    have fact : BipartiteComponentBudget.bound (12 : ℚ) 19 20=240 := by decide +kernel
    rw [fact]
    exact_mod_cast (show 240<J.edgeCount by omega)
  obtain ⟨path⟩ := C13LateTerminalPath.recruit J W.part W.c W.proper
      (by rw [left,right];decide) 12 (by decide) enough
  have charges := C13Order49SevenGap26Charges.strong G (P 0) (P 1) W.label
    (apart (by decide)) (clean 0) (clean 1) short avoid (by omega) path
  change 48+(∑ x,(charge (P 0) W.label x+charge (P 1) W.label x))≤4*W.frame.left at charges
  have total := C13LateTwoWindowLedger.exact_cuts G P W.label short @apart clean cover
  change G.edgeCount≤J.edgeCount+10+count (P 0) (P 1)+
    (∑ x,(charge (P 0) W.label x+charge (P 1) W.label x)) at total
  dsimp only [d] at low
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
      (∃ T : Triangular G,Nonempty (Survives T) ∧
        (B.order=48→(T.a=0→T.route.length≤16) ∧
          (T.a=1→T.route.length≤16) ∧ (T.a=2→T.route.length≤17)) ∧
        (B.order=49→(T.a=1→T.route.length≤18) ∧ (T.a=2→T.route.length≤19))) := by
  obtain ⟨c,D,B,member,lower,floor,two,noCycle,noStable,noSix,paths⟩ :=
    C13ColourOrder49SevenOrEight.reduce colour symm avoid
  refine ⟨c,D,B,member,lower,floor,two,noCycle,noStable,noSix,?_⟩
  rcases paths with triangle|⟨order,T,prior⟩
  · exact triangle
  have key : C13OddRimBudget.manuscriptFloor B.order=392 := by rw [order];decide
  exact (excludes T order (key ▸ floor) noCycle prior).elim

#print axioms reduce
end Erdos556External.C13ColourOrder49TriangleOnly
