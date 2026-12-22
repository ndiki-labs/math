module
import all C13Order47ProfileNumbers
import all C13Order47OneHeptagon

/-! Christian Hissibini, private. Exclude a shortest pentagon in the
C13 dense block of order 47 by recruiting the actual terminal cut. -/
namespace Erdos556External.C13Order47PureRemainder

open RamseyC12 C12RimSplice C12RostaFrame C13ShortestOddRim C13RimExterior
open C12ShortCircumference (relation edge_count)
open C13BipartiteBlock (StableCap)
open C13BipartiteDefects (side sideList size_sum oriented independent defects)
open C13TerminalSafe (Independent)
open C13TerminalMarking (weak bills)
open C13Order44PureNumbers (low sidesDebt)
open C13Order46ShoreRoutes (floor opposite_disjoint)
open C13TerminalChain C13TerminalCutNumbers
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

theorem recruit (G : Graph 47) (r : Rim G 5)
    (shorter : MissingShorterOdd G 5) (dense : floorAt 47≤G.edgeCount)
    (stable : StableCap (relation G) 20) (avoid : ¬G.ContainsCycle 13) :
    ∃ t m : Nat, ∃ label : Fin m ↪ Fin 47,
      ∃ part : Fin m → Bool, ∃ c : Bool, 2≤t ∧ t≤6 ∧
      Chain G m label (List.replicate t 5) ∧
      (∀ x y, (relation (G.induced label label.injective)).Adj x y → part x≠part y) ∧
      (side part c).card≤(side part (!c)).card ∧ (side part (!c)).card≤20 ∧
      (∃ f : Frame, f.left=m ∧ f.removed=List.replicate t 5 ∧
        f∈reachable 9 (origin 47 5) ∧
        f.edges≤(G.induced label label.injective).edgeCount) := by
  obtain ⟨E,e,tailLabel,trail,ledger,tail,seq,seen,count,remainder,endBipartite⟩ :=
    C13Order47Chain.recruit G r shorter dense stable avoid
  let label := tailLabel.trans E.label
  have chain : Chain G e.left label e.removed :=
    seq.symm ▸ Chain.cut E (by decide) (by decide) shorter ledger tail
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
  have inherited : e.edges≤H.edgeCount := hEdges ▸ remainder
  have orient := oriented H part proper c
  change H.edgeCount+(∑ x∈side part c,(defects H part c x).card)=a*b at orient
  have edgeLimit : H.edgeCount≤a*b := by omega
  let d := a*b-H.edgeCount
  have edges : H.edgeCount=a*b-d := by dsimp [d];omega
  have nDense : 389≤G.edgeCount := dense
  let t := C13Order46Numbers.pentagons e
  let rest := C13Order46Numbers.tail e
  have split : e.removed=List.replicate t 5++rest := C13Order47ProfileNumbers.shape e seen
  have actual : Chain G e.left label (List.replicate t 5++rest) := split ▸ chain
  have number : e.removed.length=t+rest.length := by rw [split];simp
  have coarse := C13Order47MixedLedger.coarse G label rest actual shorter avoid
  rw [hEdges,←number] at coarse
  change G.edgeCount≤H.edgeCount+C13Order47MixedLedger.packing t rest+e.removed.length*(2*e.left) at coarse
  have required : d+389≤C13Order47ProfileNumbers.plain e a b := by
    change d+389≤a*b+C13Order47MixedLedger.packing t rest+e.removed.length*(2*e.left)
    omega
  have natural : 389≤C13Order47ProfileNumbers.plain e a b := by omega
  obtain ⟨⟨smallA,short⟩,terminal⟩ := C13Order47ProfileNumbers.terminal e seen count a b sizes order
    (cap (!c)) (inherited.trans edgeLimit) natural
  have smallB : 4≤b := smallA.trans order
  let p := (weak H part c (floor b)).card
  let q := (weak H part (!c) (floor a)).card
  have pFit : p≤a := Finset.card_le_card (Finset.filter_subset _ _)
  have qFit : q≤b := Finset.card_le_card (Finset.filter_subset _ _)
  have fA : floor b≤b := Nat.sub_le _ _
  have fB : floor a≤a := Nat.sub_le _ _
  have paid := bills H part proper c (floor b) (floor a) fA (by exact fB)
  change max (max (p*(b-floor b+1)) (q*(a-floor a+1)))
    (p*(b-floor b+1)+q*(a-floor a+1)-p*q)≤a*b-H.edgeCount at paid
  have threshold (s : Nat) : s-floor s+1=low s := by
    change s-(s-(s-4)/2)+1=(s-4)/2+1
    omega
  rw [threshold,threshold] at paid
  change sidesDebt a b p q≤a*b-H.edgeCount at paid
  have rowsA : (∑ x∈side part c,(defects H part c x).card)≤d := by omega
  have rowsB : (∑ x∈side part (!c),(defects H part (!c) x).card)≤d := by
    have h := oriented H part proper (!c)
    rw [Bool.not_not] at h
    change H.edgeCount+_=b*a at h
    rw [Nat.mul_comm b a] at h
    omega
  obtain ⟨U,uSub,uPaths,uGain⟩ := C13Order46ShoreRoutes.select H part c d smallB rowsA
  obtain ⟨V,vSub,vPaths,vGain⟩ := C13Order46ShoreRoutes.select H part (!c) d
    (by simpa only [Bool.not_not] using smallA) rowsB
  have gainU : U.card-1=C13Order45PureNumbers.saving a b p d := uGain
  have gainV : V.card-1=C13Order45PureNumbers.saving b a q d := by simpa only [Bool.not_not] using vGain
  have marked := C13Order47MixedLedger.same_shores G label rest actual
    (fun k hk=>of_decide_eq_true (List.all_eq_true.mp short k hk)) shorter avoid U V
    (opposite_disjoint part c uSub vSub) uPaths vPaths
  rw [hEdges,edges,←number] at marked
  unfold C13WideSuffixBudget.reducedCut at marked
  rw [gainU,gainV] at marked
  have marked' : 389≤C13Order47ProfileNumbers.marked e a b p q d := nDense.trans marked
  have admissible : d≤a*b-e.edges := by dsimp [d];omega
  rcases terminal p q d pFit qFit paid admissible required marked' with pureResult|other
  · obtain ⟨same,lower,upper⟩ := pureResult
    exact ⟨e.removed.length,e.left,label,part,c,lower,upper,same ▸ chain,proper,order,cap (!c),
      e,rfl,same,seen,remainder⟩
  obtain ⟨eq,total,left,right,budget⟩ := other
  exfalso
  exact C13Order47OneHeptagon.excludes G label (eq ▸ chain) shorter nDense avoid part c proper
    total left right budget

#print axioms recruit
end Erdos556External.C13Order47PureRemainder
