module
import all C13PentagonCutDebt
import all C13PentagonTerminalNumbers
import all C13PentagonAttachments
import all C13TerminalRimContacts
import all C13TerminalSafe

/-! Christian Hissibini, private. Realize the surviving scalar profiles
on the actual retained bipartite cut, and close the pentagon splice. -/
namespace Erdos556External.C13PentagonResidualCut

open RamseyC12 C12RimSplice C12RostaFrame C13ShortestOddRim C13RimExterior
open C12ShortCircumference (relation edge_count)
open C13BipartiteDefects (side sideList size_sum oriented)
open C13TerminalChain C13TerminalCutNumbers C13TerminalMarking C13PentagonTerminalNumbers
open C13TerminalSafe (Routes)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

theorem no_removal {n m : Nat} {G : Graph n} {label : Fin m ↪ Fin n}
    (chain : Chain G m label []) :
    Function.Surjective label ∧ (G.induced label label.injective).edgeCount=G.edgeCount := by
  cases chain with
  | @stop n G =>
    let identity := Function.Embedding.refl (Fin n)
    have same : (List.finRange n).map identity=List.finRange n := List.map_id _
    have counts := G.edgeCountIn_induced identity identity.injective (List.finRange n)
    rw [same,Graph.edgeCountIn_finRange,Graph.edgeCountIn_finRange] at counts
    exact ⟨fun x=>⟨x,rfl⟩,counts⟩

private theorem paid_on {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool) (x : Fin n) :
    (relation G).degreeIn (sideList part (!c)) x≤
      ((retained (relation G) part (!c) 8).filter (fun z=>G.adj x z=true)).card+
        (weak (relation G) part (!c) 8).card := by
  let H := relation G
  let N := C13BipartiteThreePath.neighbors H part c x
  let V := retained H part (!c) 8
  let B := weak H part (!c) 8
  have fits : N⊆V.filter (fun z=>G.adj x z=true)∪B := by
    intro z hz
    obtain ⟨opp,link⟩ := C13BipartiteThreePath.neighbors_spec.mp hz
    by_cases low : H.degreeIn (sideList part (!(!c))) z<8
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨opp,low⟩)
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨opp,Nat.le_of_not_gt low⟩,link⟩)
  have cap := Finset.card_le_card fits
  have add := Finset.card_union_le (V.filter (fun z=>G.adj x z=true)) B
  change (N.card)≤_ at cap
  rw [C13BipartiteThreePath.neighbors_card] at cap
  exact cap.trans add

theorem closes {n m : Nat} (G : Graph n) (r : Rim G 5) (E : Exterior G r)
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
    Residual n e a b p q →
    Routes H U [5] → Routes H V [5] → False := by
  classical
  intro Q H a b p q U V residual routeU routeV
  have uCard : U.card=a-p := retained_card H part c 8
  have vCard : V.card=b-q := retained_card H part (!c) 8
  have uSide : U⊆side part c := Finset.filter_subset _ _
  have vSide : V⊆side part (!c) := Finset.filter_subset _ _
  have sides : a+b=m := size_sum part c
  have pFit : p≤a := Finset.card_le_card (Finset.filter_subset _ _)
  have qFit : q≤b := Finset.card_le_card (Finset.filter_subset _ _)
  obtain ⟨_,badLeft,badRight,largeLeft,largeRight,pLow,qLow,slack⟩ := residual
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
      (C13ProjectedCut.label (U∪V)).injective).edgeCount+10 := by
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
  have paidX := paid_on Q part c x
  have paidY := paid_on Q part (!c) y
  rw [Bool.not_not] at paidY
  have xDegree : 8≤H.degreeIn (sideList part (!c)) x := (Finset.mem_filter.mp hx).2
  have yDegree : 8≤H.degreeIn (sideList part c) y := by simpa only [Bool.not_not] using (Finset.mem_filter.mp hy).2
  change H.degreeIn (sideList part (!c)) x≤(V.filter (fun z=>Q.adj x z=true)).card+q at paidX
  change H.degreeIn (sideList part c) y≤(U.filter (fun z=>Q.adj y z=true)).card+p at paidY
  have xFit : 4≤(V.filter (fun z=>Q.adj x z=true)).card := by omega
  have yFit : 5≤(U.filter (fun z=>Q.adj y z=true)).card := by omega
  have returnPaths := C13ProjectedCut.paths Q part c proper U V uSide vSide largeU largeV density hx hy xFit yFit
  apply avoid
  apply C13PentagonAttachments.close G r E first last
  intro l lo hi odd
  obtain ⟨path⟩ := returnPaths l lo hi odd
  exact ⟨RamseyC9.Graph.SimplePath.liftInduced embed embed.injective path⟩

set_option pp.fullNames true in
#check @closes
#print axioms closes

end Erdos556External.C13PentagonResidualCut
