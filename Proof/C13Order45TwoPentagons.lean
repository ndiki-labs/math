module
public meta import Lean.PrivateName
import all C13Order45TwoCharges
import all C13Order44PurePentagons

/-! Christian Hissibini, private. Exclude the two-pentagon terminal
case for the dense order-45 block on its actual bipartite remainder. -/
namespace Erdos556External.C13Order45TwoPentagons

open RamseyC12 C12RimSplice C12RostaFrame C13ShortestOddRim
open C12ShortCircumference (relation edge_count)
open C13BipartiteBlock (StableCap)
open C13BipartiteDefects (side sideList size_sum oriented independent)
open C13TerminalSafe (Independent)
open C13TerminalMarking (retained weak retained_card bills)
open C13PurePentagonBudget (Paths)
open C13Order44PureNumbers
open C13Order45TwoNumbers
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "retentionOf44%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order44PurePentagons name.getId))

theorem excludes (G : Graph 45) (label : Fin 35 ↪ Fin 45)
    (chain : C13TerminalChain.Chain G 35 label [5,5]) (shorter : MissingShorterOdd G 5)
    (dense : 382≤G.edgeCount) (stable : StableCap (relation G) 20) (avoid : ¬G.ContainsCycle 13)
    (endBipartite : (relation (G.induced label label.injective)).Bipartite) : False := by
  classical
  obtain ⟨part,proper⟩ := endBipartite
  let H := relation (G.induced label label.injective)
  have parts (c : Bool) : Independent (G.induced label label.injective) (side part c) :=
    independent H part proper c
  have cap (c : Bool) : (side part c).card≤20 := by
    have count := stable ((side part c).map label) (by
      intro x hx y hy edge
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
      exact parts c i hi j hj edge)
    simpa using count
  obtain ⟨c,order⟩ : ∃ c : Bool,(side part c).card≤(side part (!c)).card := by
    by_cases h : (side part false).card≤(side part true).card
    · exact ⟨false,h⟩
    exact ⟨true,by simpa using Nat.le_of_lt (Nat.lt_of_not_ge h)⟩
  let a := (side part c).card
  let b := (side part (!c)).card
  have sizes : a+b=35 := size_sum part c
  have bCap : b≤20 := cap (!c)
  have aLow : 15≤a := by omega
  have bLow : 15≤b := by omega
  have hEdges : (G.induced label label.injective).edgeCount=H.edgeCount := (edge_count _).symm
  have orient := oriented H part proper c
  have allEdges : H.edgeCount≤a*b := by change H.edgeCount+_=a*b at orient;omega
  let d := a*b-H.edgeCount
  have dFit : d≤a*b := Nat.sub_le _ _
  have exactEdges : H.edgeCount=a*b-d := by dsimp [d];omega
  have disjoint (U V : Finset (Fin 35)) (xs : U⊆side part c) (ys : V⊆side part (!c)) :
      Disjoint U V := Finset.disjoint_left.mpr (by
    intro i hx hy
    have xSide := (C13BipartiteDefects.member part c i).mp (xs hx)
    have ySide := (C13BipartiteDefects.member part (!c) i).mp (ys hy)
    have bad := xSide.symm.trans ySide
    cases c <;> cases bad)
  let f (m : Nat) := (retentionOf44% Erdos556External.C13Order44PurePentagons.floor) m
  let p := (weak H part c (f b)).card
  let q := (weak H part (!c) (f a)).card
  have pFit : p≤a := Finset.card_le_card (Finset.filter_subset _ _)
  have qFit : q≤b := Finset.card_le_card (Finset.filter_subset _ _)
  have billsEarly := bills H part proper c (f b) (f a) (Nat.sub_le _ _)
    (by change a-(a-4)/2≤a;exact Nat.sub_le _ _)
  change max (max (p*(b-f b+1)) (q*(a-f a+1)))
    (p*(b-f b+1)+q*(a-f a+1)-p*q)≤d at billsEarly
  have fee (s : Nat) : s-f s+1=low s := by
    change s-(s-(s-4)/2)+1=(s-4)/2+1
    omega
  rw [fee,fee] at billsEarly
  let A := retained H part c (f b)
  let B := retained H part (!c) (f a)
  let U := if 5≤A.card then A else ∅
  let V := if 5≤B.card then B else ∅
  have aCard : A.card=a-p := retained_card H part c (f b)
  have bCard : B.card=b-q := by simpa only [Bool.not_not] using retained_card H part (!c) (f a)
  obtain ⟨uSub,uGain,uPaths⟩ := (retentionOf44% Erdos556External.C13Order44PurePentagons.retained_paths)
    H part c (show 4≤b by omega)
  have markedB := (retentionOf44% Erdos556External.C13Order44PurePentagons.retained_paths)
    H part (!c) (by simpa only [Bool.not_not] using (show 4≤a by omega))
  obtain ⟨vSub,vGain,vPaths⟩ := (by simpa only [Bool.not_not] using markedB :
    V⊆side part (!c) ∧ V.card-1=gain B.card ∧ Paths H V)
  change U⊆side part c at uSub
  change U.card-1=gain A.card at uGain
  change Paths H U at uPaths
  have data := C13PurePentagonBudget.account G label (t:=2) chain shorter avoid
    (70-(U.card-1)-(V.card-1)) (fun r clean=>
      C13PurePentagonBudget.cut G r label shorter avoid clean U V (disjoint U V uSub vSub) uPaths vPaths)
  rw [hEdges,exactEdges,uGain,vGain,aCard,bCard] at data
  have debt : d≤26 := defects_at_most_26 a b p q d sizes order bCap pFit qFit dFit
    billsEarly (by exact dense.trans data)
  let P := retained H part c (b-4)
  let Q := retained H part (!c) (a-4)
  let w := (weak H part c (b-4)).card
  let z := (weak H part (!c) (a-4)).card
  have pSubset : P⊆side part c := Finset.filter_subset _ _
  have qSubset : Q⊆side part (!c) := Finset.filter_subset _ _
  have paid := bills H part proper c (b-4) (a-4) (Nat.sub_le _ _) (by change a-4≤a;exact Nat.sub_le _ _)
  change max (max (w*(b-(b-4)+1)) (z*(a-(a-4)+1)))
    (w*(b-(b-4)+1)+z*(a-(a-4)+1)-w*z)≤d at paid
  rw [show b-(b-4)+1=5 by omega,show a-(a-4)+1=5 by omega] at paid
  simp only [Nat.mul_comm _ 5] at paid
  change debt5 w z≤d at paid
  have fit := max_le_iff.mp (max_le_iff.mp (paid.trans debt)).1
  have pCount : P.card=a-w := retained_card H part c (b-4)
  have qCount : Q.card=b-z := by simpa only [Bool.not_not] using retained_card H part (!c) (a-4)
  have pRoom : 5≤P.card := by omega
  have qRoom : 5≤Q.card := by omega
  have pDegree (x : Fin 35) (hx : x∈P) : b-4≤H.degreeIn (sideList part (!c)) x :=
    (Finset.mem_filter.mp hx).2
  have qDegree (y : Fin 35) (hy : y∈Q) : a-4≤H.degreeIn (sideList part c) y :=
    by simpa only [Bool.not_not] using (Finset.mem_filter.mp hy).2
  have pRoute (x : Fin 35) (hx : x∈P) (y : Fin 35) (hy : y∈P) (_ : x≠y) :
      b+4≤H.degreeIn (sideList part (!c)) x+H.degreeIn (sideList part (!c)) y := by
    have dx := pDegree x hx
    have dy := pDegree y hy
    omega
  have qRoute (x : Fin 35) (hx : x∈Q) (y : Fin 35) (hy : y∈Q) (_ : x≠y) :
      (side part !!c).card+4≤H.degreeIn (sideList part (!!c)) x+H.degreeIn (sideList part (!!c)) y := by
    simp only [Bool.not_not]
    change a+4≤_
    have dx := qDegree x hx
    have dy := qDegree y hy
    omega
  have pPaths := C13EightEdgeShore.paths H part c P pSubset pRoom
    (fun x hx y hy different=>by have h := pRoute x hx y hy different;change b+3≤_;omega) (.inl pRoute)
  have qPaths := C13EightEdgeShore.paths H part (!c) Q qSubset qRoom
    (fun x hx y hy different=>by have h := qRoute x hx y hy different;omega) (.inl qRoute)
  have feasible : a*b≤H.edgeCount+26 := by dsimp [d] at debt;omega
  have opposite (x : Fin 35) (hx : x∈P) (y : Fin 35) (hy : y∈Q)
      (l : Nat) (small : 7≤l) (big : l≤11) (parity : l%2=1) : Nonempty (H.SimplePath l x y) :=
    C13Order45OppositeRoutes.paths H part c proper aLow bLow feasible x y (pSubset hx) (qSubset hy)
      (pDegree x hx) (qDegree y hy) l small big parity
  have cut := C13PurePentagonBudget.account G label (t:=2) chain shorter avoid
    (max P.card Q.card+1+2*(35-P.card-Q.card)) (fun r clean=>
      C13Order45TwoCharges.charge G r label shorter avoid clean P Q (disjoint P Q pSubset qSubset)
        pPaths qPaths opposite)
  rw [hEdges,pCount,qCount] at cut
  have discarded : 35-(a-w)-(b-z)=w+z := by
    have ws : w≤a := Finset.card_le_card (Finset.filter_subset _ _)
    have zs : z≤b := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  rw [discarded] at cut
  have remaining : H.edgeCount≤a*b-debt5 w z := by rw [exactEdges];omega
  have limit := final a b w z sizes order bCap (paid.trans debt)
  change G.edgeCount≤H.edgeCount+20+2*(max (a-w) (b-z)+1+2*(w+z)) at cut
  omega

#print axioms excludes
end Erdos556External.C13Order45TwoPentagons
