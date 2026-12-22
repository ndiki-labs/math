module
import all C13Order47PureNumbers

/-! Christian Hissibini, private. Consume the reflected pure-pentagon
ledger on the exact bipartite remainder selected by the order-47 proof. -/
namespace Erdos556External.C13Order47PureFinishes

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation edge_count)
open C13BipartiteDefects (side size_sum oriented defects)
open C13TerminalMarking (weak bills)
open C13Order46ShoreRoutes (floor select opposite_disjoint)
open C13Order44PureNumbers (sidesDebt low)
open C13Order45PureNumbers (saving)
open C13HeavyPentagonBudget (heavyPack accounts)
open C13PentagonPartitionBudget (image)
open C13PartitionEdgeLedger (directed)
open C13Order47PureNumbers
open C13OppositeTerminalBudget (rate)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

theorem same {n m : Nat} (G : Graph n) (L : Fin m ↪ Fin n) (part : Fin m→Bool) (c : Bool)
    (proper : ∀ x y,(relation (G.induced L L.injective)).Adj x y→part x≠part y)
    (smallA : 4≤(side part c).card) (smallB : 4≤(side part (!c)).card)
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13) :
    ∃ p q : Nat,
      let a := (side part c).card
      let b := (side part (!c)).card
      let d := a*b-(G.induced L L.injective).edgeCount
      p≤a ∧ q≤b ∧ sidesDebt a b p q≤d ∧
      (∀ R : Rim G 5,Disjoint (Set.range R.vertices) (Set.range L) →
        directed G (image R.vertices) (image L)≤2*m-saving a b p d-saving b a q d) := by
  let H := relation (G.induced L L.injective)
  let a := (side part c).card
  let b := (side part (!c)).card
  let d := a*b-(G.induced L L.injective).edgeCount
  let p := (weak H part c (floor b)).card
  let q := (weak H part (!c) (floor a)).card
  have hEdge : H.edgeCount=(G.induced L L.injective).edgeCount := edge_count _
  have pFit : p≤a := Finset.card_le_card (Finset.filter_subset _ _)
  have qFit : q≤b := Finset.card_le_card (Finset.filter_subset _ _)
  have paid := bills H part proper c (floor b) (floor a) (Nat.sub_le _ _) (Nat.sub_le _ _)
  change max (max (p*(b-floor b+1)) (q*(a-floor a+1)))
    (p*(b-floor b+1)+q*(a-floor a+1)-p*q)≤a*b-H.edgeCount at paid
  have threshold (s : Nat) : s-floor s+1=low s := by
    change s-(s-(s-4)/2)+1=(s-4)/2+1
    omega
  rw [threshold,threshold,hEdge] at paid
  have rowsA := oriented H part proper c
  change H.edgeCount+_=a*b at rowsA
  rw [hEdge] at rowsA
  have rowsB := oriented H part proper (!c)
  rw [Bool.not_not,hEdge] at rowsB
  change _+_=b*a at rowsB
  rw [Nat.mul_comm b a] at rowsB
  obtain ⟨U,uSub,uPaths,uGain⟩ := select H part c d smallB (by dsimp [d];omega)
  obtain ⟨V,vSub,vPaths,vGain⟩ := select H part (!c) d
    (by simpa only [Bool.not_not] using smallA) (by dsimp [d];omega)
  have gainU : U.card-1=saving a b p d := uGain
  have gainV : V.card-1=saving b a q d := by simpa only [Bool.not_not] using vGain
  refine ⟨p,q,pFit,qFit,paid,?_⟩
  intro R clean
  have bound := C13PurePentagonBudget.cut G R L short avoid clean U V (opposite_disjoint part c uSub vSub)
    (fun x hx y hy ne=>uPaths x hx y hy ne 8 (by decide) (by decide) (by decide))
    (fun x hx y hy ne=>vPaths x hx y hy ne 8 (by decide) (by decide) (by decide))
  rwa [gainU,gainV] at bound

theorem many {m t : Nat} (G : Graph 47) (L : Fin m ↪ Fin 47)
    (chain : C13TerminalChain.Chain G m L (List.replicate t 5))
    (large : 3≤t) (small : t≤6) (short : MissingShorterOdd G 5)
    (dense : 389≤G.edgeCount) (avoid : ¬G.ContainsCycle 13)
    (part : Fin m→Bool) (c : Bool) (proper : ∀ x y,(relation (G.induced L L.injective)).Adj x y→part x≠part y)
    (order : (side part c).card≤(side part (!c)).card) (cap : (side part (!c)).card≤20) : False := by
  let H := G.induced L L.injective
  let a := (side part c).card
  let b := (side part (!c)).card
  let d := a*b-H.edgeCount
  have sides : a+b=m := size_sum part c
  have actual := C13TerminalCharges.Chain.size chain
  simp only [List.sum_replicate,Nat.nsmul_eq_mul] at actual
  have total : a+b=47-5*t := by rw [Nat.mul_comm t 5] at actual;omega
  have bound := oriented (relation H) part proper c
  rw [edge_count H] at bound
  change H.edgeCount+_=a*b at bound
  have e : H.edgeCount=a*b-d := by dsimp [d];omega
  have first := accounts G L chain short avoid (2*m) (fun r clean=>C13PentagonTerminalContacts.coarse G r L short clean)
  change G.edgeCount≤H.edgeCount+heavyPack t+t*(2*m) at first
  rw [e] at first
  have plain : 389+d≤a*b+heavyPack t+2*(a+b)*t := by rw [sides,Nat.mul_comm (2*m) t];dsimp [d];omega
  have aFit : 4≤a := by
    have checked : ∀ t a b : Fin 21,3≤t.val→t.val≤6→a.val+b.val=47-5*t.val→a.val≤b.val →
        389≤a.val*b.val+heavyPack t.val+2*(a.val+b.val)*t.val→4≤a.val := by decide +kernel
    exact checked ⟨t,by omega⟩ ⟨a,by change a≤b at order;change b≤20 at cap;omega⟩
      ⟨b,by change b≤20 at cap;omega⟩ large small total order (by change 389≤a*b+heavyPack t+2*(a+b)*t;omega)
  obtain ⟨p,q,pFit,qFit,paid,savingBound⟩ := same G L part c proper aFit (aFit.trans order) short avoid
  have markedBound := accounts G L chain short avoid _ savingBound
  change G.edgeCount≤H.edgeCount+heavyPack t+t*(2*m-saving a b p d-saving b a q d) at markedBound
  rw [e,←sides] at markedBound
  have windowBound : 4*(a+b)<a*b-d → 389≤base t a b d-2*t := by
    intro h
    rw [sides,←e] at h
    obtain ⟨W⟩ := C13TwoTerminalWindows.recruit H part proper h
    have windows := accounts G L chain short avoid (2*m-2)
      (fun r fresh=>C13TwoTerminalWindows.charge G r L short avoid fresh W)
    change G.edgeCount≤H.edgeCount+heavyPack t+t*(2*m-2) at windows
    have balance : t*(2*m-2)+2*t=2*(a+b)*t := by
      rw [←sides] at actual
      have mPositive : 1≤m := by omega
      rw [sides,Nat.mul_comm (2*m) t,Nat.mul_comm 2 t,←Nat.mul_add,Nat.sub_add_cancel (by omega : 2≤2*m)]
    unfold base
    rw [←e,←balance]
    omega
  obtain ⟨⟨manyPairs,positive,fits⟩,finish⟩ :=
    profile t a b p q d large small total order cap pFit qFit paid (Nat.sub_le _ _) plain
      (dense.trans markedBound) windowBound
  let rho := (H.edgeCount-1)/m
  have maximal : rho*m≤H.edgeCount-1 := Nat.div_mul_le_self _ _
  have ePos : 0<H.edgeCount := by rwa [e]
  have enough : rho*m<H.edgeCount := by omega
  rw [sides,←e] at fits
  obtain ⟨W⟩ := C13TerminalEndpointPairs.recruit H part rho proper enough fits
  have qPairs : leastPairs t≤C13TerminalEndpointPairs.number (2*rho+2) := by
    have eq : rho=(a*b-d-1)/(a+b) := by unfold rho;rw [e,sides]
    rw [eq]
    exact manyPairs
  have qPositive : 0<C13TerminalEndpointPairs.number (2*rho+2) := by
    have table : ∀ t : Fin 7,3≤t.val→0<leastPairs t.val := by decide +kernel
    exact (table ⟨t,by omega⟩ large).trans_le qPairs
  obtain ⟨hh,j,s,aa,bb,i,hFit,jFit,sFit,aaFit,bbFit,iA,iB,iAB,width,support⟩ :=
    C13Order47PureSupport.account G L chain short avoid W qPositive
  have best := support_cap t hh j s aa bb i _ large small hFit jFit sFit aaFit bbFit iA iB iAB width qPairs
  have target : 778≤2*(a*b-d)+10*t+4*((a+b)*t)+extra t := by
    change _≤2*H.edgeCount+10*t+4*(m*t)+6*(t*(t-1))+4*hh+j at support
    rw [e,congrArg (fun x=>x*t) sides.symm] at support
    omega
  have survive := finish target
  have bounds : 14≤a ∧ 16≤b ∧ a+b=32 := by
    rcases survive.2 with h|h|h|h <;> omega
  have lFit : 5≤b := by omega
  have rFit : limit d≤a := by unfold limit;split <;> omega
  obtain ⟨u,v,uFit,vFit,debit,oppositeBound⟩ :=
    C13Order47OppositeCharge.charge G L part c proper 5 (limit d) lFit rFit
  obtain ⟨isReady,close⟩ := opposite t a b d u v survive uFit vFit debit
  have all := accounts G L chain short avoid _ (fun r clean=>oppositeBound isReady r clean short avoid)
  change G.edgeCount≤H.edgeCount+heavyPack t+t*rate m (a-u) (b-v) at all
  rw [e,survive.1,congrArg (fun x=>rate x (a-u) (b-v)) (sides.symm.trans bounds.2.2)] at all
  omega

#print axioms same
#print axioms many
end Erdos556External.C13Order47PureFinishes

