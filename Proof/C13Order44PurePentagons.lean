module
public meta import Lean.PrivateName
import all C13Order44ExceptionalShore

/-! Christian Hissibini, private. Exclude every terminal partition
of the order-44 dense block into at least three shortest pentagons. -/
namespace Erdos556External.C13Order44PurePentagons

open RamseyC12 C12RimSplice C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation edge_count)
open C13BipartiteBlock (StableCap)
open C13TerminalSafe (Independent)
open C13BipartiteDefects (side sideList size_sum oriented independent defects)
open C13TerminalMarking (retained weak retained_card bills)
open C13PurePentagonBudget (Paths)
open C13Order44PureNumbers
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "pureRows%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))

private def floor (b : Nat) : Nat := b-(b-4)/2

private theorem retained_paths {m : Nat} (H : RamseyC9.Graph m) (part : Fin m→Bool) (c : Bool)
    (enough : 4≤(side part (!c)).card) :
    let W := retained H part c (floor (side part (!c)).card)
    let Z := if 5≤W.card then W else ∅
    Z⊆side part c ∧ Z.card-1=gain W.card ∧ Paths H Z := by
  classical
  intro W Z
  by_cases big : 5≤W.card
  · have e : Z=W := ite_eq_left big
    rw [e]
    have subset : W⊆side part c := Finset.filter_subset _ _
    have degree (x : Fin m) (hx : x∈W) :
        floor (side part (!c)).card≤H.degreeIn (sideList part (!c)) x := (Finset.mem_filter.mp hx).2
    have reserve (x : Fin m) (hx : x∈W) (y : Fin m) (hy : y∈W) (_ : x≠y) :
        (side part (!c)).card+4≤H.degreeIn (sideList part (!c)) x+H.degreeIn (sideList part (!c)) y := by
      have dx := degree x hx
      have dy := degree y hy
      unfold floor at dx dy
      omega
    exact ⟨subset,by simp [gain,big],C13EightEdgeShore.paths H part c W subset big
      (fun x hx y hy ne=>by have h:=reserve x hx y hy ne;omega) (.inl reserve)⟩
  have e : Z=∅ := ite_eq_right big
  rw [e]
  exact ⟨Finset.empty_subset _,by simp [gain,big],fun x hx=>(Finset.notMem_empty x hx).elim⟩

theorem excludes {m t : Nat} (G : Graph 44) (label : Fin m ↪ Fin 44)
    (chain : C13TerminalChain.Chain G m label (List.replicate t 5))
    (lower : 3≤t) (shorter : MissingShorterOdd G 5) (dense : 377≤G.edgeCount)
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
  have sizes : a+b=m := size_sum part c
  have mass := C13TerminalCharges.Chain.size chain
  simp only [List.sum_replicate,Nat.nsmul_eq_mul] at mass
  have upper : t≤8 := by omega
  have total : a+b=44-5*t := by omega
  have hEdges : (G.induced label label.injective).edgeCount=H.edgeCount := (edge_count _).symm
  have plain := C13PurePentagonBudget.account G label chain shorter avoid (2*m)
    (fun r clean=>C13PentagonTerminalContacts.coarse G r label shorter clean)
  rw [hEdges] at plain
  have orient := oriented H part proper c
  change H.edgeCount+(∑ x∈side part c,(defects H part c x).card)=a*b at orient
  have need : 377≤a*b+pack t+2*(a+b)*t := by
    rw [sizes,Nat.mul_comm (2*m)]
    omega
  have smallA := lower_opposite t a b lower upper total order (cap (!c)) need
  have smallB : 4≤b := smallA.trans order
  let p := (weak H part c (floor b)).card
  let q := (weak H part (!c) (floor a)).card
  have pFit : p≤a := Finset.card_le_card (Finset.filter_subset _ _)
  have qFit : q≤b := Finset.card_le_card (Finset.filter_subset _ _)
  have fA : floor b≤b := Nat.sub_le _ _
  have fB : floor a≤a := Nat.sub_le _ _
  have paid := bills H part proper c (floor b) (floor a) fA (by simpa using fB)
  change max (max (p*(b-floor b+1)) (q*(a-floor a+1)))
    (p*(b-floor b+1)+q*(a-floor a+1)-p*q)≤a*b-H.edgeCount at paid
  have threshold (s : Nat) : s-floor s+1=low s := by
    unfold floor low
    omega
  rw [threshold,threshold] at paid
  change sidesDebt a b p q≤a*b-H.edgeCount at paid
  let A := retained H part c (floor b)
  let B := retained H part (!c) (floor a)
  let U := if 5≤A.card then A else ∅
  let V := if 5≤B.card then B else ∅
  have aCard : A.card=a-p := retained_card H part c (floor b)
  have bCard : B.card=b-q := by simpa only [Bool.not_not] using retained_card H part (!c) (floor a)
  obtain ⟨uSub,uGain,uPaths⟩ := retained_paths H part c smallB
  have statementB := retained_paths H part (!c) (by simpa only [Bool.not_not] using smallA)
  obtain ⟨vSub,vGain,vPaths⟩ := (by simpa only [Bool.not_not] using statementB :
    V⊆side part (!c) ∧ V.card-1=gain B.card ∧ Paths H V)
  change U⊆side part c at uSub
  change U.card-1=gain A.card at uGain
  change Paths H U at uPaths
  have disjoint (X Y : Finset (Fin m)) (xs : X⊆side part c) (ys : Y⊆side part (!c)) :
      Disjoint X Y := Finset.disjoint_left.mpr (by
    intro i hx hy
    have xSide := (C13BipartiteDefects.member part c i).mp (xs hx)
    have ySide := (C13BipartiteDefects.member part (!c) i).mp (ys hy)
    have bad := xSide.symm.trans ySide
    cases c <;> cases bad)
  have refined := C13PurePentagonBudget.account G label chain shorter avoid
    (2*m-(U.card-1)-(V.card-1)) (fun r clean=>
      C13PurePentagonBudget.cut G r label shorter avoid clean U V (disjoint U V uSub vSub) uPaths vPaths)
  rw [hEdges,uGain,vGain,aCard,bCard] at refined
  have numerical : t*(2*m-gain (a-p)-gain (b-q))=
      t*(2*(a+b)-gain (a-p)-gain (b-q)) := congrArg
    (fun n=>t*(2*n-gain (a-p)-gain (b-q))) sizes.symm
  rw [numerical] at refined
  have coarse : sidesDebt a b p q+377≤a*b+pack t+2*(a+b)*t := by
    rw [sizes,Nat.mul_comm (2*m)]
    omega
  have hEnd : H.edgeCount≤a*b-sidesDebt a b p q := by omega
  have improve : 377≤a*b-sidesDebt a b p q+pack t+t*(2*(a+b)-gain (a-p)-gain (b-q)) := by omega
  have finish (W : Finset (Fin m)) (Wpaths : Paths H W) :
      G.edgeCount≤H.edgeCount+pack t+t*(2*m-(W.card-1)) := by
    have noPath : Paths H (∅ : Finset (Fin m)) := fun x hx=>(Finset.notMem_empty x hx).elim
    have trimmed := C13PurePentagonBudget.account G label chain shorter avoid
      (2*m-(W.card-1)) (fun r clean=>by
      have h := C13PurePentagonBudget.cut G r label shorter avoid clean W ∅ (by simp) Wpaths noPath
      simpa using h)
    simpa only [hEdges] using trimmed
  rcases profiles t a b p q lower upper total order (cap (!c)) pFit qFit coarse improve with
    ⟨ht,ha,hb,hp,hq⟩|⟨ht,ha,hb⟩
  · have ab : a*b=90 := by rw [ha,hb]
    have m19 : m=19 := by omega
    rw [ab] at orient
    have debt : (∑ x∈side part c,(defects H part c x).card)≤20 := by
      rw [ht] at plain
      simp only [pack,Nat.reduceMul,Nat.reduceSub,Nat.reduceDiv,Nat.reduceAdd] at plain
      omega
    have hFloor : floor b=7 := by rw [hb];decide
    have count : (weak H part c 7).card=5 := by
      change (weak H part c (floor b)).card=5 at hp
      rwa [hFloor] at hp
    obtain ⟨W,_,wc,wp⟩ := C13Order44ExceptionalShore.five H part c ha hb count debt
    have contradiction := finish W wp
    rw [ht,wc] at contradiction
    have out : 5*(2*m-(4-1))=175 := by rw [m19]
    rw [out] at contradiction
    norm_num [pack] at contradiction
    have mustPay : sidesDebt a b p q=20 := by rw [ha,hb,hp,hq];decide
    rw [mustPay,ab] at paid
    omega
  have ab : a*b=49 := by rw [ha,hb]
  have m14 : m=14 := by omega
  rw [ab] at orient
  have debt : (∑ x∈side part c,(defects H part c x).card)≤8 := by
    rw [ht] at plain
    simp only [pack,Nat.reduceMul,Nat.reduceSub,Nat.reduceDiv,Nat.reduceAdd] at plain
    omega
  obtain ⟨W,_,wc,wp⟩ := C13Order44ExceptionalShore.six H part c ha hb debt
  have contradiction := finish W wp
  rw [ht,wc] at contradiction
  have out : 6*(2*m-(5-1))=144 := by rw [m14]
  rw [out] at contradiction
  norm_num [pack] at contradiction
  omega

set_option pp.fullNames true in
#check @excludes
#print axioms excludes
end Erdos556External.C13Order44PurePentagons
