module
public meta import Lean.PrivateName
import all C13Order48PairNumbers
import all C13LateTwoWindowLedger

/-! Christian Hissibini, private. Discharge the three intermediate
one-edge cuts left by the order-49 manuscript using the actual
threshold-contact lemma already proved for the preceding reduction. -/
namespace Erdos556External.C13Order49OneCutThreshold

open RamseyC12 C12RostaFrame C13ShortestOddRim C13TerminalChain
open C12ShortCircumference (relation edge_count)
open C13BipartiteDefects (side oriented)
open C13Order48ThresholdRoutes (cost)
open C13Order48ThresholdContact (capTwo)
open C13Order48PairNumbers (Parameters base spent lastIndex)
open C13RimCutContacts (count)
open C13Order47AttachmentSums (charge)
open scoped BigOperators

noncomputable local instance : Fintype (Option (Fin 2)) :=
  C13PentagonPartitionBudget.optionFintype

set_option autoImplicit false
set_option maxRecDepth 16384

macro "pairNumberFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order48PairNumbers name.getId))

private def thresholds : Parameters := ⟨7,7,11,10⟩

private def checked (d : Nat) : Bool :=
  (List.range (min 19 (d/8)+1)).all fun p =>
    (List.range (min 20 (d/8)+1)).all fun q =>
      (List.range (min p (d/10)+1)).all fun r =>
        let s := lastIndex 19 20 d thresholds p q r
        decide (spent 19 20 thresholds p q r s≤d →
          base 19 20 d 1+capTwo 19 20 7 7 11 10 p q r s 1≤391)

private theorem checks : ∀ i : Fin 3, checked (108+i.val)=true := by
  decide +kernel

private theorem numeric (d p q r s : Nat) (lo : 108≤d) (hi : d≤110)
    (pFit : p≤19) (qFit : q≤20) (rFit : r≤p) (sFit : s≤q)
    (paid : spent 19 20 thresholds p q r s≤d) :
    base 19 20 d 1+capTwo 19 20 7 7 11 10 p q r s 1≤391 := by
  let i : Fin 3 := ⟨d-108,by omega⟩
  have index : 108+i.val=d := by dsimp [i];omega
  have passed := checks i
  rw [index] at passed
  have rowPaid := (max_le_iff.mp (max_le_iff.mp paid).1)
  have ⟨hp,hr⟩ := (pairNumberFact% Erdos556External.C13Order48PairNumbers.floor)
    20 7 11 p r d (by decide) (by decide) rFit rowPaid.1
  have ⟨hq,_⟩ := (pairNumberFact% Erdos556External.C13Order48PairNumbers.floor)
    19 7 10 q s d (by decide) (by decide) sFit rowPaid.2
  have pP := List.all_eq_true.mp passed p (List.mem_range.mpr (by omega))
  have qP := List.all_eq_true.mp pP q (List.mem_range.mpr (by omega))
  have rP := List.all_eq_true.mp qP r (List.mem_range.mpr (by omega))
  have ⟨up,stillPaid⟩ := (pairNumberFact% Erdos556External.C13Order48PairNumbers.last_index)
    19 20 d p q r s thresholds sFit paid
  have result := (of_decide_eq_true rP : _ → _) stillPaid
  exact (Nat.add_le_add_left
    ((pairNumberFact% Erdos556External.C13Order48PairNumbers.cap_mono)
      19 20 7 7 11 10 p q r s _ 1 up) _).trans result

theorem excludes {m : Nat} (G : Graph 49) (F : Fin m ↪ Fin 49)
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (part : Fin m→Bool) (c : Bool)
    (proper : ∀ x y,(relation (G.induced F F.injective)).Adj x y→part x≠part y)
    (left : (side part c).card=19) (right : (side part (!c)).card=20)
    (P : Fin 2→Rim G 5)
    (apart : ∀ {i j}, i≠j → Disjoint (Set.range (P i).vertices) (Set.range (P j).vertices))
    (clean : ∀ i,Disjoint (Set.range (P i).vertices) (Set.range F))
    (cover : (Finset.univ : Finset (Option (Fin 2))).biUnion (C13PentagonPartitionBudget.block P F)=Finset.univ)
    (cut : count (P 0) (P 1)=1)
    (lo : 108≤380-(G.induced F F.injective).edgeCount)
    (hi : 380-(G.induced F F.injective).edgeCount≤110) :
    G.edgeCount≤391 := by
  classical
  let R := P 0
  let S := P 1
  let J := G.induced F F.injective
  let d := 380-J.edgeCount
  have edges : J.edgeCount≤380 := by
    have bill := oriented (relation J) part proper c
    rw [edge_count,left,right] at bill
    omega
  obtain ⟨p,q,r,s,hr,hs,hp,hq,paid,fees⟩ :=
    C13Order48ThresholdContact.account G R S F (apart (by decide)) (clean 0) (clean 1)
      short avoid part c proper 7 7 11 10 1 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by change 0<1 → 0<count (P 0) (P 1);omega) (by omega)
  rw [left] at hp
  rw [right] at hq
  rw [left,right] at paid fees
  change spent 19 20 thresholds p q r s≤d at paid
  have close := numeric d p q r s lo hi hp hq hr hs paid
  have actual := C13LateTwoWindowLedger.exact_cuts G P F short @apart clean cover
  change G.edgeCount≤J.edgeCount+10+count (P 0) (P 1)+(∑ x,(charge R F x+charge S F x)) at actual
  rw [cut] at actual
  unfold base at close
  dsimp only [d] at close
  omega

set_option pp.fullNames true in
#check @excludes
#print axioms excludes

end Erdos556External.C13Order49OneCutThreshold
