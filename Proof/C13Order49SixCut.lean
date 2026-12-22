module
public meta import Lean.PrivateName
import all C13Order48PairNumbers
import all C13Order49Pair27
import all C13Order49RemainderPath27
import all C13LateTwoWindowLedger

/-! Christian Hissibini, private. Exclude the six-edge cut between the two actual pentagons. -/
namespace Erdos556External.C13Order49SixCut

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

macro "sixCutNumber%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order48PairNumbers name.getId))

private def thresholds (d : Nat) : Parameters :=
  if 100≤d ∧ d≤103 then ⟨6,6,12,10⟩ else ⟨7,7,11,10⟩

private def checked (d : Nat) : Bool :=
  let z := thresholds d
  (List.range (min 19 (d/(z.h+1))+1)).all fun p =>
    (List.range (min 20 (d/(z.l+1))+1)).all fun q =>
      (List.range (min p (d/(20-z.u+1))+1)).all fun r =>
        let s := lastIndex 19 20 d z p q r
        decide (spent 19 20 z p q r s≤d →
          base 19 20 d 6+capTwo 19 20 z.h z.l z.u z.v p q r s 2≤391)

private theorem block_0 : ∀ j : Fin 4, checked (52+j.val)=true := by decide +kernel
private theorem block_1 : ∀ j : Fin 4, checked (56+j.val)=true := by decide +kernel
private theorem block_2 : ∀ j : Fin 4, checked (60+j.val)=true := by decide +kernel
private theorem block_3 : ∀ j : Fin 4, checked (64+j.val)=true := by decide +kernel
private theorem block_4 : ∀ j : Fin 4, checked (68+j.val)=true := by decide +kernel
private theorem block_5 : ∀ j : Fin 4, checked (72+j.val)=true := by decide +kernel
private theorem block_6 : ∀ j : Fin 4, checked (76+j.val)=true := by decide +kernel
private theorem block_7 : ∀ j : Fin 4, checked (80+j.val)=true := by decide +kernel
private theorem block_8 : ∀ j : Fin 4, checked (84+j.val)=true := by decide +kernel
private theorem block_9 : ∀ j : Fin 4, checked (88+j.val)=true := by decide +kernel
private theorem block_10 : ∀ j : Fin 4, checked (92+j.val)=true := by decide +kernel
private theorem block_11 : ∀ j : Fin 4, checked (96+j.val)=true := by decide +kernel
private theorem block_12 : ∀ j : Fin 4, checked (100+j.val)=true := by decide +kernel
private theorem block_13 : ∀ j : Fin 4, checked (104+j.val)=true := by decide +kernel
private theorem block_14 : ∀ j : Fin 4, checked (108+j.val)=true := by decide +kernel
private theorem block_15 : ∀ j : Fin 4, checked (112+j.val)=true := by decide +kernel
private theorem block_16 : ∀ j : Fin 4, checked (116+j.val)=true := by decide +kernel

private theorem coverage (d : Nat) (lo : 52≤d) (hi : d≤119) : checked d=true := by
  let u := d-52
  have fit : u/4<17 := by dsimp [u];omega
  let j : Fin 4 := ⟨u%4,Nat.mod_lt _ (by decide)⟩
  have eq : 52+4*(u/4)+j.val=d := by
    dsimp [j,u]
    omega
  have pieces (k : Fin 17) : checked (52+4*k.val+j.val)=true := by
    fin_cases k <;> first
    | exact block_0 j
    | exact block_1 j
    | exact block_2 j
    | exact block_3 j
    | exact block_4 j
    | exact block_5 j
    | exact block_6 j
    | exact block_7 j
    | exact block_8 j
    | exact block_9 j
    | exact block_10 j
    | exact block_11 j
    | exact block_12 j
    | exact block_13 j
    | exact block_14 j
    | exact block_15 j
    | exact block_16 j
  exact eq ▸ pieces ⟨u/4,fit⟩

private theorem valid_parameters (d : Nat) :
    C13Order48PairNumbers.valid 19 20 2 (thresholds d) := by
  unfold thresholds
  split <;> decide +kernel

private theorem numeric (d p q r s : Nat) (lo : 52≤d) (hi : d≤119)
    (pFit : p≤19) (qFit : q≤20) (rFit : r≤p) (sFit : s≤q)
    (paid : spent 19 20 (thresholds d) p q r s≤d) :
    let z := thresholds d
    base 19 20 d 6+capTwo 19 20 z.h z.l z.u z.v p q r s 2≤391 := by
  let z := thresholds d
  have parameters := valid_parameters d
  have passed := coverage d lo hi
  have rowPaid := max_le_iff.mp (max_le_iff.mp paid).1
  have ⟨hp,hr⟩ := (sixCutNumber% Erdos556External.C13Order48PairNumbers.floor)
    20 z.h z.u p r d parameters.2.2.1 parameters.2.2.2.1 rFit rowPaid.1
  have ⟨hq,_⟩ := (sixCutNumber% Erdos556External.C13Order48PairNumbers.floor)
    19 z.l z.v q s d parameters.2.2.2.2.1 parameters.2.2.2.2.2.1 sFit rowPaid.2
  have pP := List.all_eq_true.mp passed p (List.mem_range.mpr (by change p < min 19 (d/(z.h+1))+1;omega))
  have qP := List.all_eq_true.mp pP q (List.mem_range.mpr (by change q < min 20 (d/(z.l+1))+1;omega))
  have rP := List.all_eq_true.mp qP r (List.mem_range.mpr (by change r < min p (d/(20-z.u+1))+1;omega))
  have ⟨up,stillPaid⟩ := (sixCutNumber% Erdos556External.C13Order48PairNumbers.last_index)
    19 20 d p q r s z sFit paid
  have result := (of_decide_eq_true rP : _ → _) stillPaid
  exact (Nat.add_le_add_left
    ((sixCutNumber% Erdos556External.C13Order48PairNumbers.cap_mono)
      19 20 z.h z.l z.u z.v p q r s _ 2 up) _).trans result

private theorem excludesBelow {m : Nat} (G : Graph 49) (F : Fin m ↪ Fin 49)
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (part : Fin m→Bool) (c : Bool)
    (proper : ∀ x y,(relation (G.induced F F.injective)).Adj x y→part x≠part y)
    (left : (side part c).card=19) (right : (side part (!c)).card=20)
    (P : Fin 2→Rim G 5)
    (apart : ∀ {i j}, i≠j → Disjoint (Set.range (P i).vertices) (Set.range (P j).vertices))
    (clean : ∀ i,Disjoint (Set.range (P i).vertices) (Set.range F))
    (cover : (Finset.univ : Finset (Option (Fin 2))).biUnion (C13PentagonPartitionBudget.block P F)=Finset.univ)
    (cut : count (P 0) (P 1)=6)
    (lo : 52≤380-(G.induced F F.injective).edgeCount)
    (hi : 380-(G.induced F F.injective).edgeCount≤119) :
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
  let z := thresholds d
  have parameters := valid_parameters d
  obtain ⟨p,q,r,s,hr,hs,hp,hq,paid,fees⟩ :=
    C13Order48ThresholdContact.account G R S F (apart (by decide)) (clean 0) (clean 1)
      short avoid part c proper z.h z.l z.u z.v 2
      (by rw [right];exact parameters.1) (left.symm ▸ parameters.2.1)
      (by rw [right];exact ⟨parameters.2.2.1,parameters.2.2.2.1⟩)
      (by rw [left];exact ⟨parameters.2.2.2.2.1,parameters.2.2.2.2.2.1⟩)
      (by rw [right];exact parameters.2.2.2.2.2.2.1)
      (by rw [left];exact parameters.2.2.2.2.2.2.2)
      (fun _=>by change 0<count (P 0) (P 1);omega) (fun _=>by change 2≤count (P 0) (P 1);omega)
  rw [left] at hp
  rw [right] at hq
  rw [left,right] at paid fees
  change spent 19 20 z p q r s≤d at paid
  have close := numeric d p q r s lo hi hp hq hr hs paid
  have actual := C13LateTwoWindowLedger.exact_cuts G P F short @apart clean cover
  change G.edgeCount≤J.edgeCount+10+count (P 0) (P 1)+(∑ x,(charge R F x+charge S F x)) at actual
  change base 19 20 d 6+capTwo 19 20 z.h z.l z.u z.v p q r s 2≤391 at close
  unfold base at close
  dsimp only [d] at close
  omega


theorem excludes {m : Nat} (G : Graph 49) (F : Fin m ↪ Fin 49)
    (chain : Chain G m F [5,5])
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (part : Fin m→Bool) (c : Bool) (proper : ∀ x y,(relation (G.induced F F.injective)).Adj x y→part x≠part y)
    (left : (side part c).card=19) (right : (side part (!c)).card=20)
    (P : Fin 2→Rim G 5)
    (apart : ∀ {i j}, i≠j → Disjoint (Set.range (P i).vertices) (Set.range (P j).vertices))
    (clean : ∀ i,Disjoint (Set.range (P i).vertices) (Set.range F))
    (cover : (Finset.univ : Finset (Option (Fin 2))).biUnion (C13PentagonPartitionBudget.block P F)=Finset.univ)
    (cut : count (P 0) (P 1)=6)
    (lo : 52≤380-(G.induced F F.injective).edgeCount)
    (hi : 380-(G.induced F F.injective).edgeCount≤120) : G.edgeCount≤391 := by
  classical
  let J := G.induced F F.injective
  let d := 380-J.edgeCount
  change d≤120 at hi
  by_cases less : d≤119
  · exact excludesBelow G F short avoid part c proper left right P @apart clean cover cut lo less
  have bills := oriented (relation J) part proper c
  rw [edge_count,left,right] at bills
  change J.edgeCount+_=380 at bills
  have equal : J.edgeCount=260 := by dsimp [d] at hi less;omega
  obtain ⟨walk⟩ := C13Order49RemainderPath27.recruit J part c proper left right equal
  have charges := C13Order49Pair27.one_edge G (P 0) (P 1) F (apart (by decide))
      (clean 0) (clean 1) (by omega) short avoid walk
  have size : m=39 := by
    have h := C13TerminalCharges.Chain.size chain
    change 49=m+10 at h
    omega
  rw [show 4*m=156 by rw [size]] at charges
  have actual := C13LateTwoWindowLedger.exact_cuts G P F short @apart clean cover
  change G.edgeCount≤J.edgeCount+10+count (P 0) (P 1)+(∑ x,(charge (P 0) F x+charge (P 1) F x)) at actual
  omega

#print axioms excludes
end Erdos556External.C13Order49SixCut
