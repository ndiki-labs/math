module
public meta import Lean.PrivateName
import all C13Order48PairNumbers
import all C13Order49EmptyCutAccount
import all C13Order49RemainderPath27
import all C13PentagonMotifCheck0
import all C13PentagonMotifCharges
import all C13LateTwoWindowLedger

/-! Christian Hissibini, private. Exclude the empty cut between the two remaining pentagons. -/
namespace Erdos556External.C13Order49EmptyCut

open RamseyC12 C12RostaFrame C13ShortestOddRim C13TerminalChain
open C12ShortCircumference (relation edge_count)
open C13BipartiteDefects (side oriented)
open C13Order48ThresholdRoutes (cost)
open C13Order49EmptyCutAccount (Within Possible cash account)
open C13BipartiteBlock (StableCap)
open C12RostaRed C13RimExterior
open Erdos556.OddWindows (Path)
open C13Order48PairNumbers (Parameters base spent lastIndex)
open C13RimCutContacts (count)
open C13Order47AttachmentSums (charge)
open scoped BigOperators

noncomputable local instance : Fintype (Option (Fin 2)) :=
  C13PentagonPartitionBudget.optionFintype

set_option autoImplicit false
set_option maxRecDepth 16384

macro "emptyNumberFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order48PairNumbers name.getId))

private def thresholds (d : Nat) : Parameters :=
  if 87≤d ∧ d≤96 then ⟨6,6,12,8⟩ else if d=98 ∨ d=100 then ⟨6,6,8,8⟩ else ⟨7,7,9,9⟩

private def checked (d : Nat) : Bool :=
  let z := thresholds d
  (List.range (min 19 (d/(z.h+1))+1)).all fun p =>
    (List.range (min 20 (d/(z.l+1))+1)).all fun q =>
      (List.range (min p (d/(20-z.u+1))+1)).all fun r =>
        (List.range (min q (d/(19-z.v+1))+1)).all fun s =>
          decide (Possible 19 20 z.h z.l z.u z.v p q r s →
            spent 19 20 z p q r s≤d →
            390-d+cash 19 20 z.h z.l z.u z.v p q r s≤391)

private theorem block_0 : ∀ j : Fin 3,checked (60+j.val)=true := by decide +kernel
private theorem block_1 : ∀ j : Fin 3,checked (63+j.val)=true := by decide +kernel
private theorem block_2 : ∀ j : Fin 3,checked (66+j.val)=true := by decide +kernel
private theorem block_3 : ∀ j : Fin 3,checked (69+j.val)=true := by decide +kernel
private theorem block_4 : ∀ j : Fin 3,checked (72+j.val)=true := by decide +kernel
private theorem block_5 : ∀ j : Fin 3,checked (75+j.val)=true := by decide +kernel
private theorem block_6 : ∀ j : Fin 3,checked (78+j.val)=true := by decide +kernel
private theorem block_7 : ∀ j : Fin 3,checked (81+j.val)=true := by decide +kernel
private theorem block_8 : ∀ j : Fin 3,checked (84+j.val)=true := by decide +kernel
private theorem block_9 : ∀ j : Fin 3,checked (87+j.val)=true := by decide +kernel
private theorem block_10 : ∀ j : Fin 3,checked (90+j.val)=true := by decide +kernel
private theorem block_11 : ∀ j : Fin 3,checked (93+j.val)=true := by decide +kernel
private theorem block_12 : ∀ j : Fin 3,checked (96+j.val)=true := by decide +kernel
private theorem block_13 : ∀ j : Fin 3,checked (99+j.val)=true := by decide +kernel
private theorem block_14 : ∀ j : Fin 3,checked (102+j.val)=true := by decide +kernel
private theorem block_15 : ∀ j : Fin 3,checked (105+j.val)=true := by decide +kernel
private theorem block_16 : ∀ j : Fin 3,checked (108+j.val)=true := by decide +kernel
private theorem block_17 : ∀ j : Fin 3,checked (111+j.val)=true := by decide +kernel
private theorem block_18 : ∀ j : Fin 3,checked (114+j.val)=true := by decide +kernel
private theorem block_19 : ∀ j : Fin 3,checked (117+j.val)=true := by decide +kernel

private theorem coverage (d : Nat) (lo : 60≤d) (hi : d≤119) : checked d=true := by
  let u := d-60
  have fit : u/3<20 := by dsimp [u];omega
  let j : Fin 3 := ⟨u%3,Nat.mod_lt _ (by decide)⟩
  have eq : 60+3*(u/3)+j.val=d := by dsimp [u,j];omega
  have pieces (i : Fin 20) : checked (60+3*i.val+j.val)=true := by
    fin_cases i <;> first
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
    | exact block_17 j
    | exact block_18 j
    | exact block_19 j
  exact eq ▸ pieces ⟨u/3,fit⟩

private theorem valid_parameters (d : Nat) :
    C13Order48PairNumbers.valid 19 20 0 (thresholds d) := by
  unfold thresholds
  split <;> try decide +kernel
  split <;> decide +kernel

private theorem numeric (d p q r s : Nat) (lo : 60≤d) (hi : d≤119)
    (pFit : p≤19) (qFit : q≤20) (rFit : r≤p) (sFit : s≤q)
    (paid : spent 19 20 (thresholds d) p q r s≤d)
    (feasible : Possible 19 20 (thresholds d).h (thresholds d).l
      (thresholds d).u (thresholds d).v p q r s) :
    let z := thresholds d
    390-d+cash 19 20 z.h z.l z.u z.v p q r s≤391 := by
  let z := thresholds d
  have parameters := valid_parameters d
  have passed := coverage d lo hi
  have rowPaid := max_le_iff.mp (max_le_iff.mp paid).1
  have ⟨hp,hr⟩ := (emptyNumberFact% Erdos556External.C13Order48PairNumbers.floor)
    20 z.h z.u p r d parameters.2.2.1 parameters.2.2.2.1 rFit rowPaid.1
  have ⟨hq,hs⟩ := (emptyNumberFact% Erdos556External.C13Order48PairNumbers.floor)
    19 z.l z.v q s d parameters.2.2.2.2.1 parameters.2.2.2.2.2.1 sFit rowPaid.2
  have pP := List.all_eq_true.mp passed p (List.mem_range.mpr (by change p < min 19 (d/(z.h+1))+1;omega))
  have qP := List.all_eq_true.mp pP q (List.mem_range.mpr (by change q < min 20 (d/(z.l+1))+1;omega))
  have rP := List.all_eq_true.mp qP r (List.mem_range.mpr (by change r < min p (d/(20-z.u+1))+1;omega))
  have sP := List.all_eq_true.mp rP s (List.mem_range.mpr (by change s < min q (d/(19-z.v+1))+1;omega))
  exact (of_decide_eq_true sP : _ → _ → _) feasible paid

theorem excludes {m : Nat} (G : Graph 49) (F : Fin m ↪ Fin 49)
    (chain : Chain G m F [5,5])
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (stable : StableCap (relation G) 20)
    (part : Fin m→Bool) (c : Bool)
    (proper : ∀ x y,(relation (G.induced F F.injective)).Adj x y→part x≠part y)
    (left : (side part c).card=19) (right : (side part (!c)).card=20)
    (P : Fin 2→Rim G 5)
    (apart : ∀ {i j},i≠j→Disjoint (Set.range (P i).vertices) (Set.range (P j).vertices))
    (clean : ∀ i,Disjoint (Set.range (P i).vertices) (Set.range F))
    (cover : (Finset.univ : Finset (Option (Fin 2))).biUnion (C13PentagonPartitionBudget.block P F)=Finset.univ)
    (cut : count (P 0) (P 1)=0)
    (lo : 60≤380-(G.induced F F.injective).edgeCount)
    (hi : 380-(G.induced F F.injective).edgeCount≤120) : G.edgeCount≤391 := by
  classical
  let J := G.induced F F.injective
  let d := 380-J.edgeCount
  let P₀ := P 0
  let P₁ := P 1
  have pApart : Disjoint (Set.range P₀.vertices) (Set.range P₁.vertices) := apart (by decide)
  have edges := oriented (relation J) part proper c
  rw [edge_count,left,right] at edges
  change J.edgeCount+_=380 at edges
  have actual := C13LateTwoWindowLedger.exact_cuts G P F short @apart clean cover
  change G.edgeCount≤J.edgeCount+10+count P₀ P₁+(∑ x,(charge P₀ F x+charge P₁ F x)) at actual
  have noCross : count P₀ P₁=0 := cut
  rw [noCross] at actual
  change 60≤d at lo
  change d≤120 at hi
  by_cases below : d≤119
  · let z := thresholds d
    have parameters := valid_parameters d
    obtain ⟨p,q,r,s,hr,hs,hp,hq,possible,paid,fees⟩ :=
      account G P₀ P₁ F pApart (clean 0) (clean 1) short avoid part c proper chain stable noCross
        z.h z.l z.u z.v (by rw [right];exact parameters.1) (by rw [left];exact parameters.2.1)
        (by rw [right];exact ⟨parameters.2.2.1,parameters.2.2.2.1⟩)
        (by rw [left];exact ⟨parameters.2.2.2.2.1,parameters.2.2.2.2.2.1⟩)
    rw [left] at hp
    rw [right] at hq
    rw [left,right] at possible paid fees
    have total := numeric d p q r s lo below hp hq hr hs paid possible
    change 390-d+cash 19 20 z.h z.l z.u z.v p q r s≤391 at total
    have remainder : J.edgeCount+d=380 := by dsimp [d];omega
    omega
  have atEquality : J.edgeCount=260 := by dsimp [d] at below hi;omega
  obtain ⟨walk⟩ := C13Order49RemainderPath27.recruit J part c proper left right atEquality
  have checked := C13PentagonMotifCheck0.checked 27 (by decide) (by decide)
  have pBill := C13PentagonMotifCharges.single G P₀ P₁ F pApart (clean 0) (clean 1)
    short avoid walk (by decide) checked
  have qBill := C13PentagonMotifCharges.single G P₁ P₀ F pApart.symm (clean 1) (clean 0)
    short avoid walk (by decide) checked
  have size : m=39 := by
    have eq := C13TerminalCharges.Chain.size chain
    change 49=m+10 at eq
    omega
  rw [show C13PentagonMotifWindows.credit 0 27=18 by decide +kernel,show 2*m=78 by rw [size]] at pBill qBill
  rw [Finset.sum_add_distrib] at actual
  omega

#print axioms excludes
end Erdos556External.C13Order49EmptyCut
