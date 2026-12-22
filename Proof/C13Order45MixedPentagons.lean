module
import all C13Order45Chain

/-! Christian Hissibini, private. Exclude mixed shortest-odd-rim
deletion chains in the actual order-45 dense block. -/
namespace Erdos556External.C13Order45MixedPentagons

open RamseyC12 C12RimSplice C12RostaFrame C13ShortestOddRim C13OddRimBudget
open C12ShortCircumference (relation edge_count)
open C13BipartiteBlock (StableCap)
open C13BipartiteDefects (side sideList size_sum oriented independent)
open C13TerminalCutNumbers
open C13TerminalSafe (Independent)
open C13TerminalMarking (retained weak retained_card bills)
open C13Order44PureNumbers (low gain sidesDebt)
open C13Order45MixedNumbers
open C13WideSuffixBudget (reducedCut)
open C13ShortMarkedPaths (Routes)
set_option autoImplicit false
set_option maxRecDepth 16384

private abbrev floor (n : Nat) : Nat := n-(n-4)/2

private theorem cohort {m : Nat} (H : RamseyC9.Graph m) (part : Fin m→Bool) (c : Bool)
    (enough : 4≤(side part (!c)).card) :
    let W := retained H part c (floor (side part (!c)).card)
    let Z := if 5≤W.card then W else ∅
    Z⊆side part c ∧ Z.card-1=gain W.card ∧ Routes H Z := by
  classical
  intro W Z
  by_cases big : 5≤W.card
  · have e : Z=W := ite_eq_left big
    rw [e]
    have subset : W⊆side part c := Finset.filter_subset _ _
    refine ⟨subset,by simp [gain,big],C13ShortMarkedPaths.paths H part c W subset big ?_⟩
    intro x hx
    have dx : floor (side part (!c)).card≤H.degreeIn (sideList part (!c)) x :=
      (Finset.mem_filter.mp hx).2
    unfold floor at dx
    omega
  have e : Z=∅ := ite_eq_right big
  rw [e]
  exact ⟨Finset.empty_subset _,by simp [gain,big],fun x hx=>(Finset.notMem_empty x hx).elim⟩

private theorem ledger {m : Nat} (G : Graph 45) (label : Fin m ↪ Fin 45) (e : Frame)
    (shape : mix e) (chain : C13TerminalChain.Chain G m label e.removed)
    (shorter : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (U V : Finset (Fin m)) (apart : Disjoint U V)
    (uRoutes : Routes (relation (G.induced label label.injective)) U)
    (vRoutes : Routes (relation (G.induced label label.injective)) V) :
    G.edgeCount≤(G.induced label label.injective).edgeCount+
      packing e+e.removed.length*reducedCut m U.card V.card := by
  have h := C13WideMixedBudget.account G label (tail e) (shape.1 ▸ chain)
    (fun k hk=>of_decide_eq_true (List.all_eq_true.mp shape.2 k hk))
    shorter avoid U V apart uRoutes vRoutes
  have count : e.removed.length=pentagons e+(tail e).length := by rw [shape.1];simp
  simpa only [count,packing] using h

theorem excludes (G : Graph 45) (e : Frame) (label : Fin e.left ↪ Fin 45)
    (chain : C13TerminalChain.Chain G e.left label e.removed)
    (seen : e∈reachable 9 (C13TerminalChain.origin 45 5)) (notPure : ¬pureRims e)
    (originalDense : e.edges≤(G.induced label label.injective).edgeCount)
    (shorter : MissingShorterOdd G 5) (dense : 382≤G.edgeCount)
    (stable : StableCap (relation G) 20) (avoid : ¬G.ContainsCycle 13)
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
  have sizes : a+b=e.left := size_sum part c
  have hEdges : (G.induced label label.injective).edgeCount=H.edgeCount := (edge_count _).symm
  have orient := oriented H part proper c
  change H.edgeCount+_=a*b at orient
  have edgeLimit : H.edgeCount≤a*b := by omega
  have input : e.edges≤H.edgeCount := hEdges ▸ originalDense
  have allowed := shape e seen notPure
  have empty : Routes H (∅ : Finset (Fin e.left)) := fun x hx=>(Finset.notMem_empty x hx).elim
  have coarse := ledger G label e allowed chain shorter avoid ∅ ∅ (by simp) empty empty
  simp only [hEdges,reducedCut,Finset.card_empty,Nat.zero_sub,Nat.sub_zero] at coarse
  have budget : 382≤plain e a b := by
    unfold plain
    rw [Nat.mul_comm (2*e.left)]
    omega
  obtain ⟨aSmall,arithmetic⟩ := terminal e seen notPure a b sizes order (cap (!c)) (input.trans edgeLimit) budget
  have bSmall := aSmall.trans order
  let p := (weak H part c (floor b)).card
  let q := (weak H part (!c) (floor a)).card
  have pFit : p≤a := Finset.card_le_card (Finset.filter_subset _ _)
  have qFit : q≤b := Finset.card_le_card (Finset.filter_subset _ _)
  have paid := bills H part proper c (floor b) (floor a) (Nat.sub_le _ _)
    (by change floor a≤a;exact Nat.sub_le _ _)
  change max (max (p*(b-floor b+1)) (q*(a-floor a+1)))
    (p*(b-floor b+1)+q*(a-floor a+1)-p*q)≤a*b-H.edgeCount at paid
  have threshold (s : Nat) : s-floor s+1=low s := by
    change s-(s-(s-4)/2)+1=(s-4)/2+1
    omega
  rw [threshold,threshold] at paid
  change sidesDebt a b p q≤a*b-H.edgeCount at paid
  let A := retained H part c (floor b)
  let B := retained H part (!c) (floor a)
  let U := if 5≤A.card then A else ∅
  let V := if 5≤B.card then B else ∅
  have aCard : A.card=a-p := retained_card H part c (floor b)
  have bCard : B.card=b-q := by simpa only [Bool.not_not] using retained_card H part (!c) (floor a)
  obtain ⟨uSub,uGain,uPaths⟩ := cohort H part c bSmall
  have statementB := cohort H part (!c) (by simpa only [Bool.not_not] using aSmall)
  obtain ⟨vSub,vGain,vPaths⟩ := (by simpa only [Bool.not_not] using statementB :
    V⊆side part (!c) ∧ V.card-1=gain B.card ∧ Routes H V)
  change U⊆side part c at uSub
  change U.card-1=gain A.card at uGain
  change Routes H U at uPaths
  have disjoint : Disjoint U V := Finset.disjoint_left.mpr (by
    intro i hx hy
    have xSide := (C13BipartiteDefects.member part c i).mp (uSub hx)
    have ySide := (C13BipartiteDefects.member part (!c) i).mp (vSub hy)
    have bad := xSide.symm.trans ySide
    cases c <;> cases bad)
  have tight := ledger G label e allowed chain shorter avoid U V disjoint uPaths vPaths
  rw [hEdges] at tight
  unfold reducedCut at tight
  rw [uGain,vGain,aCard,bCard] at tight
  have endCap : H.edgeCount≤a*b-sidesDebt a b p q := by omega
  have excludes := arithmetic p q pFit qFit (paid.trans (Nat.sub_le_sub_left input (a*b)))
  unfold useful at excludes
  omega

#print axioms excludes
end Erdos556External.C13Order45MixedPentagons
