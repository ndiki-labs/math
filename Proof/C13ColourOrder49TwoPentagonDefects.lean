module
import all C13ColourOrder47ShorterReturns
import all C13Order49OneCutReduction
import all C13Order49OneCutThreshold
import all C13Order49TwoPentagonLow

/-! Christian Hissibini, private. Recover the two disjoint pentagons
and the exact defects of their real bipartite remainder. -/
namespace Erdos556External.C13ColourOrder49TwoPentagonDefects

open RamseyC12 C12RostaFrame C13ShortestOddRim C13TerminalChain
open C13ColourTerminalTwoOrMixed (TwoOrMixed)
open C13BipartiteDefects (side)
open C12ShortCircumference (relation)
open C13RimCutContacts (count)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

noncomputable local instance : Fintype (Option (Fin 2)) :=
  C13PentagonPartitionBudget.optionFintype

private theorem noTriangle {n m : Nat} {G : Graph n} {F : Fin m ↪ Fin n}
    (chain : Chain G m F [5,5]) : MissingShorterOdd G 5 := by
  cases chain
  assumption

theorem defects {n : Nat} {G : Graph n} (T : TwoOrMixed G)
    (order : n=49) (dense : C13OddRimBudget.manuscriptFloor n≤G.edgeCount)
    (two : (relation G).IsTwoConnected) (avoid : ¬G.ContainsCycle 13)
    (pure : T.witness.witness.witness.frame.removed=[5,5]) :
    let W := T.witness.witness.witness
    let defect := 380-(G.induced W.label W.label.injective).edgeCount
    ∃ P : Fin 2→Rim G 5,
      (∀ {i j},i≠j → Disjoint (Set.range (P i).vertices) (Set.range (P j).vertices)) ∧
      (∀ i,Disjoint (Set.range (P i).vertices) (Set.range W.label)) ∧
      (Finset.univ : Finset (Option (Fin 2))).biUnion
          (C13PentagonPartitionBudget.block P W.label)=Finset.univ ∧
      (side W.part W.c).card=19 ∧ (side W.part (!W.c)).card=20 ∧
      16<defect ∧ defect≤164 ∧ (count (P 0) (P 1)=1 →
        defect≤155 ∧ ¬(108≤defect ∧ defect≤110) ∧ ¬(120≤defect ∧ defect≤139)) := by
  subst n
  change 392≤G.edgeCount at dense
  let W := T.witness.witness.witness
  have chain : Chain G W.frame.left W.label [5,5] := pure ▸ W.chain
  have short := noTriangle chain
  have remainSize : W.frame.left=39 := by
    have paid := C13TerminalCharges.Chain.size chain
    change 49=W.frame.left+10 at paid
    omega
  have size : (side W.part W.c).card+(side W.part (!W.c)).card=39 :=
    (C13BipartiteDefects.size_sum W.part W.c).trans remainSize
  have sorted := W.sorted
  have largest := W.largest
  have left : (side W.part W.c).card=19 := by omega
  have right : (side W.part (!W.c)).card=20 := by omega
  obtain ⟨P,apart,clean,cover⟩ := C13PentagonPartitionBudget.realize (t:=2) chain
  have payment := C13LateTwoWindowLedger.exact_cuts G P W.label short @apart clean cover
  have paid : (∑ x : Fin W.frame.left,
      (C13Order47AttachmentSums.charge (P 0) W.label x+
        C13Order47AttachmentSums.charge (P 1) W.label x))≤156 := by
    calc
      _ ≤ ∑ _x : Fin W.frame.left, 4 := by
        apply Finset.sum_le_sum
        intro x _
        exact Nat.add_le_add (C13Order47AttachmentSums.cap G (P 0) W.label short (clean 0) x)
          (C13Order47AttachmentSums.cap G (P 1) W.label short (clean 1) x)
      _ = 156 := by rw [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,remainSize]
  have cutCap : count (P 0) (P 1)≤10 := by
    exact C13PentagonCutMatching.count_at_most_ten G _ _ short (apart (by decide))
  refine ⟨P,@apart,clean,cover,left,right,?_,?_,?_⟩
  · by_contra! hx
    exact C13Order49TwoPentagonLow.excludes_very_dense G W.label short avoid two W.part W.c
      W.proper left right P @apart clean cover hx
  · change 380-(G.induced W.label W.label.injective).edgeCount≤164
    omega
  change count (P 0) (P 1)=1 → _
  intro cut
  refine ⟨?_,?_,?_⟩
  · change 380-(G.induced W.label W.label.injective).edgeCount≤155
    omega
  · rintro ⟨low,high⟩
    exact (not_le_of_gt dense) (C13Order49OneCutThreshold.excludes G W.label short avoid
      W.part W.c W.proper left right P @apart clean cover cut low high)
  change ¬(120≤380-(G.induced W.label W.label.injective).edgeCount ∧
    380-(G.induced W.label W.label.injective).edgeCount≤139)
  rintro ⟨low,high⟩
  exact C13Order49OneCutReduction.excludes G W.label chain short avoid W.part W.c
    W.proper left right dense P @apart clean cover cut (by omega) (by omega)

#print axioms defects
end Erdos556External.C13ColourOrder49TwoPentagonDefects
