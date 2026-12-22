module
public meta import Lean.PrivateName
import all C13PentagonCutDebt
import all C13PentagonTerminalNumbers
import all C13PentagonAttachments
import all C13TerminalRimContacts
import all C13TerminalSafe

import all C13PentagonResidualCut
import all C13ProjectedCut19

/-! Christian Hissibini, private. Join the two actual attachment
vertices in the regular profiles of a single-pentagon deletion. -/
namespace Erdos556External.C13SinglePentagonRegularCut

open RamseyC12 C12RimSplice C12RostaFrame C13ShortestOddRim C13RimExterior
open C12ShortCircumference (relation edge_count)
open C13BipartiteDefects (side sideList size_sum oriented)
open C13TerminalChain C13TerminalCutNumbers C13TerminalMarking C13PentagonTerminalNumbers
open C13TerminalSafe (Routes)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

open C13PentagonResidualCut (no_removal)

macro "singlePentagonPaid%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PentagonResidualCut name.getId))

theorem regular_closes {n m : Nat} (G : Graph n) (r : Rim G 5) (E : Exterior G r)
    (shorter : MissingShorterOdd G 5) (dense : floorAt n≤G.edgeCount)
    (ledger : G.edgeCount≤5+(∑ i,E.contact i)+E.graph.edgeCount)
    (avoid : ¬G.ContainsCycle 13)
    (embed : Fin m ↪ Fin (n-5)) (chain : Chain E.graph m embed [])
    (e : Frame) (cycles : e.removed=[5]) (size : e.left=m)
    (part : Fin m→Bool)
    (proper : ∀ i j,(relation (E.graph.induced embed embed.injective)).Adj i j→part i≠part j)
    (c : Bool) :
    let Q := E.graph.induced embed embed.injective
    let H := relation Q
    let a := (side part c).card
    let b := (side part (!c)).card
    let p := (weak H part c 8).card
    let q := (weak H part (!c) 8).card
    let U := retained H part c 8
    let V := retained H part (!c) 8
    (17≤a-p ∧ 17≤b-q ∧ p≤3 ∧ q≤3 ∧ totalCap e a b p q≤floorAt n+19) →
    (totalCap e a b p q-sideSlack a p<floorAt n ∧
     totalCap e a b p q-sideSlack b q<floorAt n) →
    Routes H U [5] → Routes H V [5] → False := by
  classical
  intro Q H a b p q U V residual attachments routeU routeV
  have uCard : U.card=a-p := retained_card H part c 8
  have vCard : V.card=b-q := retained_card H part (!c) 8
  have uSide : U⊆side part c := Finset.filter_subset _ _
  have vSide : V⊆side part (!c) := Finset.filter_subset _ _
  have sides : a+b=m := size_sum part c
  have pFit : p≤a := Finset.card_le_card (Finset.filter_subset _ _)
  have qFit : q≤b := Finset.card_le_card (Finset.filter_subset _ _)
  obtain ⟨largeLeft,largeRight,pLow,qLow,slack⟩ := residual
  obtain ⟨badLeft,badRight⟩ := attachments
  have fitA : 8≤a := by omega
  have fitB : 8≤b := by omega
  have largeU : 17≤U.card := by omega
  have largeV : 17≤V.card := by omega
  have uAttach := C13TerminalRimContacts.good_shore G r E embed (by decide) (by decide) (by decide)
    shorter avoid U (routeU 5 List.mem_cons_self)
  have vAttach := C13TerminalRimContacts.good_shore G r E embed (by decide) (by decide) (by decide)
    shorter avoid V (routeV 5 List.mem_cons_self)
  obtain ⟨_,_,_,uCap⟩ := uAttach
  obtain ⟨_,_,_,vCap⟩ := vAttach
  let u := ∑ i∈U,E.contact (embed i)
  let v := ∑ i∈V,E.contact (embed i)
  change u≤U.card+(if U.card=1 then 1 else 0) at uCap
  change v≤V.card+(if V.card=1 then 1 else 0) at vCap
  have uc : u≤sideSlack a p := by rwa [uCard] at uCap
  have vc : v≤sideSlack b q := by rwa [vCard] at vCap
  have apart : Disjoint U V := Finset.disjoint_left.mpr (by
    intro x hx hy
    have l := (C13BipartiteDefects.member part c x).mp (uSide hx)
    have r := (C13BipartiteDefects.member part (!c) x).mp (vSide hy)
    have conflict := l.symm.trans r
    cases c <;> cases conflict)
  obtain ⟨surj,edgeExact⟩ := no_removal chain
  let equivalence := Equiv.ofBijective embed ⟨embed.injective,surj⟩
  have mapped : (∑ i : Fin m,E.contact (embed i))=∑ i,E.contact i :=
    Equiv.sum_comp equivalence E.contact
  let D := Finset.univ \ (U∪V)
  have complete : (U∪V)∪D=Finset.univ := by
    ext x
    by_cases h : x∈U∪V <;> simp [D,h]
  have noOverlap : Disjoint (U∪V) D := Finset.disjoint_left.mpr
    (fun x hx hy=>(Finset.mem_sdiff.mp hy).2 hx)
  have total := Finset.card_union_of_disjoint noOverlap
  rw [complete,Finset.card_univ,Fintype.card_fin,Finset.card_union_of_disjoint apart,uCard,vCard] at total
  have remain : D.card=p+q := by omega
  have other : (∑ x∈D,E.contact (embed x))≤2*(p+q) := by
    have h := Finset.sum_le_sum (s:=D) (fun x _=>E.cap (by decide) (by decide) shorter (embed x))
    simpa only [Finset.sum_const,Nat.nsmul_eq_mul,remain,Nat.mul_comm] using h
  rw [←mapped,←complete,Finset.sum_union noOverlap,Finset.sum_union apart,←edgeExact] at ledger
  have whole : G.edgeCount≤5+u+v+2*(p+q)+H.edgeCount := by
    have same : Q.edgeCount=H.edgeCount := (edge_count _).symm
    change G.edgeCount≤5+(u+v+_)+Q.edgeCount at ledger
    omega
  let debt := twoDebts e a b p q
  have rowBills : debt≤a*b-H.edgeCount := by
    have bills := C13TerminalMarking.bills H part proper c 8 8 fitB fitA
    simpa only [debt,twoDebts,cycles,degreeFloor,List.length_cons,List.length_nil,if_true] using bills
  have endBound : H.edgeCount≤a*b-debt := by
    have cut := oriented H part proper c
    change H.edgeCount+_=a*b at cut
    omega
  have eCap : totalCap e a b p q=a*b-debt+5+sideSlack a p+sideSlack b q+2*(p+q) := by
    unfold totalCap
    rw [cycles]
    change a*b-debt+5+0+1*(a+b+p+q+(if a-p=1 then 1 else 0)+(if b-q=1 then 1 else 0))=_
    unfold sideSlack
    omega
  have uPos : 0<u := by
    by_contra! empty
    omega
  have vPos : 0<v := by
    by_contra! empty
    omega
  have density : U.card*V.card≤(Q.induced (C13ProjectedCut.label (U∪V))
      (C13ProjectedCut.label (U∪V)).injective).edgeCount+19 := by
    have paid := C13PentagonCutDebt.account Q part c proper fitA fitB
    have hCount : Q.edgeCount=H.edgeCount := (edge_count _).symm
    change Q.edgeCount+max (max (p*(b-8+1)) (q*(a-8+1)))
      (p*(b-8+1)+q*(a-8+1)-p*q)+U.card*V.card≤
        a*b+(Q.induced (C13ProjectedCut.label (U∪V)) (C13ProjectedCut.label (U∪V)).injective).edgeCount at paid
    have debtValue : debt=max (max (p*(b-8+1)) (q*(a-8+1)))
        (p*(b-8+1)+q*(a-8+1)-p*q) := by simp [debt,twoDebts,cycles,degreeFloor]
    rw [←debtValue,hCount] at paid
    have payFits : debt≤a*b := by omega
    omega
  have existsAttachment (W : Finset (Fin m)) (pos : 0<∑ i∈W,E.contact (embed i)) :
      ∃ x∈W,0<E.contact (embed x) := by
    by_contra! no
    have all : (∑ i∈W,E.contact (embed i))=0 :=
      Finset.sum_eq_zero (fun i hi=>Nat.eq_zero_of_le_zero (no i hi))
    omega
  obtain ⟨x,hx,first⟩ := existsAttachment U uPos
  obtain ⟨y,hy,last⟩ := existsAttachment V vPos
  have paidX := (singlePentagonPaid% Erdos556External.C13PentagonResidualCut.paid_on) Q part c x
  have paidY := (singlePentagonPaid% Erdos556External.C13PentagonResidualCut.paid_on) Q part (!c) y
  rw [Bool.not_not] at paidY
  have xDegree : 8≤H.degreeIn (sideList part (!c)) x := (Finset.mem_filter.mp hx).2
  have yDegree : 8≤H.degreeIn (sideList part c) y := by simpa only [Bool.not_not] using (Finset.mem_filter.mp hy).2
  change H.degreeIn (sideList part (!c)) x≤(V.filter (fun z=>Q.adj x z=true)).card+q at paidX
  change H.degreeIn (sideList part c) y≤(U.filter (fun z=>Q.adj y z=true)).card+p at paidY
  have xFit : 5≤(V.filter (fun z=>Q.adj x z=true)).card := by omega
  have yFit : 5≤(U.filter (fun z=>Q.adj y z=true)).card := by omega
  have returnPaths := C13ProjectedCut19.paths Q part c proper U V uSide vSide largeU largeV density hx hy xFit yFit
  apply avoid
  apply C13PentagonAttachments.close G r E first last
  intro l lo hi odd
  obtain ⟨path⟩ := returnPaths l lo hi odd
  exact ⟨RamseyC9.Graph.SimplePath.liftInduced embed embed.injective path⟩

set_option pp.fullNames true in
#check @regular_closes
#print axioms regular_closes

end Erdos556External.C13SinglePentagonRegularCut
