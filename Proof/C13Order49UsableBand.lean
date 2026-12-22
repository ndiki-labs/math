module
import all C13Order49UsableNumbers
import all C13LateTwoWindowLedger

/-! Exclude the remaining middle defects for cuts of at most eight.
Only same-shore returns are needed in this band. -/
namespace Erdos556External.C13Order49UsableBand

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation)
open C13BipartiteDefects (side)
open C13RimCutContacts (count)
open C13Order47AttachmentSums (charge)
open C13Order49UsableAccount (Need)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

noncomputable local instance : Fintype (Option (Fin 2)) :=
  C13PentagonPartitionBudget.optionFintype

theorem excludes {m : Nat} (G : Graph 49) (F : Fin m ↪ Fin 49)
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (part : Fin m→Bool) (c : Bool)
    (proper : ∀ x y,(relation (G.induced F F.injective)).Adj x y→part x≠part y)
    (left : (side part c).card=19) (right : (side part (!c)).card=20)
    (P : Fin 2→Rim G 5)
    (apart : ∀ {i j},i≠j→Disjoint (Set.range (P i).vertices) (Set.range (P j).vertices))
    (clean : ∀ i,Disjoint (Set.range (P i).vertices) (Set.range F))
    (cover : (Finset.univ : Finset (Option (Fin 2))).biUnion (C13PentagonPartitionBudget.block P F)=Finset.univ)
    (cutLow : 0<count (P 0) (P 1)) (cutHigh : count (P 0) (P 1)≤8)
    (band : let d:=380-(G.induced F F.injective).edgeCount
      (99≤d ∧ d≤105) ∨ (110≤d ∧ d≤111)) :
    G.edgeCount≤391 := by
  let J := G.induced F F.injective
  let d := 380-J.edgeCount
  change (99≤d ∧ d≤105) ∨ (110≤d ∧ d≤111) at band
  have actual := C13LateTwoWindowLedger.exact_cuts G P F short @apart clean cover
  change G.edgeCount≤J.edgeCount+10+count (P 0) (P 1)+(∑ x,(charge (P 0) F x+charge (P 1) F x)) at actual
  rcases band with ⟨lo,hi⟩|⟨lo,hi⟩
  · have edges : 380≤J.edgeCount+105 := by dsimp only [d] at hi;omega
    obtain ⟨u,v,w,e,hu,hw,hv,he,cv,ce,paid,chargeCap⟩ :=
      C13Order49UsableAccount.two_shores G (P 0) (P 1) F (apart (by decide)) (clean 0)
        (clean 1) short avoid cutLow part c proper left right 105 10 11 9 10 (by decide) edges
        (by intro k h1 h2; norm_num [Need]; omega)
        (by intro k h1 h2; norm_num [Need]; omega)
        (by intro k h1 h2; norm_num [Need]; omega)
        (by intro k h1 h2; norm_num [Need]; omega)
    have tight := C13Order49UsableNumbers.lower u v w e hu hw hv he cv ce paid
    dsimp only [d] at lo
    omega
  have edges : 380≤J.edgeCount+111 := by dsimp only [d] at hi;omega
  obtain ⟨u,v,w,e,hu,hw,hv,he,cv,ce,paid,chargeCap⟩ :=
    C13Order49UsableAccount.two_shores G (P 0) (P 1) F (apart (by decide)) (clean 0)
      (clean 1) short avoid cutLow part c proper left right 111 9 10 8 9 (by decide) edges
      (by intro k h1 h2; norm_num [Need]; omega)
      (by intro k h1 h2; norm_num [Need]; omega)
      (by intro k h1 h2; norm_num [Need]; omega)
      (by intro k h1 h2; norm_num [Need]; omega)
  have tight := C13Order49UsableNumbers.upper u v w e hu hw hv he cv ce paid
  dsimp only [d] at lo
  omega

#print axioms excludes
end Erdos556External.C13Order49UsableBand
