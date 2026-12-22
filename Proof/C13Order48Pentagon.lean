module
public meta import Lean.PrivateName
import all C13Order48PairNumbers
import all C13Order48Reduction
import all C13Order48PairLow

/-! Christian Hissibini, private. Consume the actual two-pentagon cut
and exclude order 48 from the shortest-pentagon branch. -/
namespace Erdos556External.C13Order48Pentagon

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation edge_count)
open C13TerminalChain
open C13TerminalCutNumbers (floorAt)
open C13BipartiteBlock (StableCap)
open C13BipartiteDefects (side sideList size_sum oriented defects)
open C13RimCutContacts (count)
open C13PentagonPartitionBudget (image block)
open C13PartitionEdgeLedger (directed)
open C13Order47AttachmentSums (charge cap)
open C13Order48PairNumbers
open C13Order48PathOrders (order)
open C13Order48ShortSplice (SameSix Across)
open Erdos556.OddWindows (Path)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "terminalRowContacts48%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PentagonTerminalContacts name.getId))

private theorem exact_pair {m : Nat} (G : Graph 48) (L : Fin m ↪ Fin 48)
    (chain : Chain G m L [5,5])
    (short : MissingShorterOdd G 5) (dense : 391≤G.edgeCount) (avoid : ¬G.ContainsCycle 13)
    (two : (relation G).IsTwoConnected)
    (part : Fin m→Bool) (c : Bool)
    (proper : ∀ x y,(relation (G.induced L L.injective)).Adj x y→part x≠part y)
    (sorted : (side part c).card≤(side part (!c)).card) (small : (side part (!c)).card≤20) : False := by
  classical
  have sizeChain := C13TerminalCharges.Chain.size chain
  change 48=m+10 at sizeChain
  have mEq : m=38 := by omega
  obtain ⟨F,apart,clean,cover⟩ := C13PentagonPartitionBudget.realize (t:=2) chain
  let P := F 0
  let Q := F 1
  have pq : Disjoint (Set.range P.vertices) (Set.range Q.vertices) := apart (by decide)
  let J := G.induced L L.injective
  let H := relation J
  let a := (side part c).card
  let b := (side part (!c)).card
  let d := a*b-J.edgeCount
  have sides : a+b=38 := (size_sum part c).trans mEq
  change a≤b at sorted
  change b≤20 at small
  have shape : sizes a b := by unfold sizes;omega
  have aMin : 18≤a := by omega
  have bMin : 19≤b := by omega
  have eH : H.edgeCount=J.edgeCount := edge_count _
  have rowLeft := oriented H part proper c
  have rowRight := oriented H part proper (!c)
  rw [eH] at rowLeft
  rw [eH,Bool.not_not] at rowRight
  change J.edgeCount+(∑ y∈side part (!c),(defects H part (!c) y).card)=b*a at rowRight
  rw [Nat.mul_comm b a] at rowRight
  change J.edgeCount+(∑ x∈side part c,(defects H part c x).card)=a*b at rowLeft
  have e : J.edgeCount=a*b-d := by dsimp [d];omega
  have productCap : a*b≤361 := by rcases shape with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] <;> decide
  let s := count P Q
  have capS : s≤10 := by
    change count P Q≤10
    rw [←C13RimCutContacts.cut,C13PartitionEdgeLedger.rim_cross]
    exact C13PentagonCutMatching.count_at_most_ten G P Q short pq
  let k := if s=0 then 0 else if s=1 then 1 else 10
  have kCases : (k=0 ∧ s=0) ∨ (k=1 ∧ s=1) ∨ (k=10 ∧ 2≤s) := by
    by_cases z : s=0
    · exact Or.inl ⟨by simp [k,z],z⟩
    by_cases o : s=1
    · exact Or.inr (Or.inl ⟨by simp [k,o],o⟩)
    exact Or.inr (Or.inr ⟨by simp [k,z,o],by omega⟩)
  have kForm : cuts k := by
    rcases kCases with h|h|h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    exact Or.inr (Or.inr h.1)
  have sk : s≤k := by rcases kCases with h|h|h <;> omega
  have kLe : k≤10 := by rcases kCases with h|h|h <;> omega
  have strong : 2≤k→2≤s := by rcases kCases with h|h|h <;> omega
  have kBridge : 0<k→0<s := by rcases kCases with h|h|h <;> omega
  have link : (if 2≤s then 0 else 2)=(if 2≤k then 0 else 2) := by
    by_cases packed : 2≤k
    · rw [ite_eq_left packed,ite_eq_left (strong packed)]
    rw [ite_eq_right packed,ite_eq_right (fun h=>packed (h.trans sk))]
  have physical := C13LateTwoWindowLedger.exact_cuts G F L short @apart clean cover
  have total : G.edgeCount≤base a b d k+(∑ x,(charge P L x+charge Q L x)) := by
    change G.edgeCount≤J.edgeCount+10+s+(∑ x,(charge P L x+charge Q L x)) at physical
    unfold base
    omega
  have fee (v : Nat)
      (cutBound : ∀ R : Rim G 5,Disjoint (Set.range R.vertices) (Set.range L)→
        directed G (image R.vertices) (image L)≤v) :
      G.edgeCount≤base a b d k+2*v := by
    have px := cutBound P (clean 0)
    have qx := cutBound Q (clean 1)
    have sumP := (terminalRowContacts48% Erdos556External.C13PentagonTerminalContacts.count_on) P L Finset.univ
    have sumQ := (terminalRowContacts48% Erdos556External.C13PentagonTerminalContacts.count_on) Q L Finset.univ
    change directed G (image P.vertices) (image L)=∑ x,charge P L x at sumP
    change directed G (image Q.vertices) (image L)=∑ x,charge Q L x at sumQ
    rw [Finset.sum_add_distrib,←sumP,←sumQ] at total
    omega
  have vacuum := fee (2*m) (fun R clean=>C13PentagonTerminalContacts.coarse G R L short clean)
  have eFloor : 219≤a*b-d := by unfold base at vacuum;omega
  have dFit : d≤142 := by have h : d≤a*b := Nat.sub_le _ _;omega
  obtain ⟨walk⟩ := C13Order48PathOrders.recruit J part c proper sorted (by omega : 0<m)
  have qSize : order a b J.edgeCount≤m :=
    by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective walk.vertex walk.injective
  have qNonempty : 0<order a b J.edgeCount := by
    unfold order
    split
    · omega
    have lower (xs : List Nat) (s : Nat) : s≤xs.foldl max s := by
      induction xs generalizing s with
      | nil => rfl
      | cons x rest ih => exact (Nat.le_max_left s x).trans (ih _)
    exact (by decide : 0<1).trans_le (lower _ _)
  have windowBound := C13LateTwoWindowLedger.charge_windows G F L short avoid @apart clean walk qNonempty (qSize.trans (by omega))
  change C13LateWindowSchedule.credit 2 (if 2≤s then 0 else 2) (order a b J.edgeCount)+
    (∑ x,(charge P L x+charge Q L x))≤4*m at windowBound
  rw [link,e] at windowBound
  have costWindow : 391+window a b d k≤base a b d k+152 := by unfold window;omega
  have billL : (∑ x∈side part c,(defects H part c x).card)≤d := by dsimp [d];omega
  have billR : (∑ x∈side part (!c),(defects H part (!c) x).card)≤d := by dsimp [d];omega
  obtain ⟨U,uSub,uRoutes,uGain⟩ := C13Order48ShoreSaving.select H part c d billL
  obtain ⟨V,vSub,vRoutes,vGain⟩ := C13Order48ShoreSaving.select H part (!c) d billR
  have availU : C13Order48ShoreSaving.saving a b d≤U.card-1 := uGain
  have availV : C13Order48ShoreSaving.saving b a d≤V.card-1 := by simpa only [Bool.not_not] using vGain
  have useShore := fee (76-C13Order48ShoreSaving.saving a b d-C13Order48ShoreSaving.saving b a d)
    (fun R cleanR=>by
      have bound := C13PurePentagonBudget.cut G R L short avoid cleanR U V
        (C13Order46ShoreRoutes.opposite_disjoint part c uSub vSub)
        (fun x hx y hy ne=>uRoutes hx hy ne) (fun x hx y hy ne=>vRoutes hx hy ne)
      exact bound.trans (by omega))
  have correctedBound : 391≤corrected a b d k := dense.trans useShore
  obtain ⟨p,q,pFit,qFit,paid,mark⟩ := C13Order47PureFinishes.same G L part c proper
    (by omega : 4≤a) (by omega : 4≤b) short avoid
  have markedFee := fee _ mark
  change G.edgeCount≤base a b d k+2*(2*m-C13Order45PureNumbers.saving a b p d-
    C13Order45PureNumbers.saving b a q d) at markedFee
  rw [show 2*m=76 by omega] at markedFee
  have ⟨parametersOK,check⟩ := evaluate a b d k shape kForm dFit
  rcases check eFloor costWindow correctedBound p q pFit qFit paid (dense.trans markedFee) with smallD|largeD
  · exact C13Order48PairLow.low G P Q L two (C13Order48PairLow.cover_graph F L cover) pq (clean 0) (clean 1) short avoid part c proper
      shape (by omega) smallD dense capS physical
  let Z := choose a k d
  obtain ⟨p,q,r,s,rFit,sFit,pFit,qFit,paid,fees⟩ :=
    C13Order48ThresholdContact.account G P Q L pq (clean 0) (clean 1) short avoid part c proper
      Z.h Z.l Z.u Z.v k parametersOK.1 parametersOK.2.1 ⟨parametersOK.2.2.1,parametersOK.2.2.2.1⟩
      ⟨parametersOK.2.2.2.2.1,parametersOK.2.2.2.2.2.1⟩ parametersOK.2.2.2.2.2.2.1 parametersOK.2.2.2.2.2.2.2
      kBridge strong
  have done := high a b d k p q r s parametersOK largeD pFit qFit rFit sFit paid
  change (∑ x,(charge P L x+charge Q L x))≤
    C13Order48ThresholdContact.capTwo a b Z.h Z.l Z.u Z.v p q r s k at fees
  change base a b d k+C13Order48ThresholdContact.capTwo a b Z.h Z.l Z.u Z.v p q r s k<391 at done
  omega

theorem excludes (G : Graph 48) (r : Rim G 5)
    (short : MissingShorterOdd G 5) (dense : floorAt 48≤G.edgeCount)
    (stable : StableCap (relation G) 20) (avoid : ¬G.ContainsCycle 13)
    (two : (relation G).IsTwoConnected) : False := by
  obtain ⟨m,L,part,c,chain,proper,sorted,small⟩ := C13Order48Reduction.twoPentagons G r short dense stable avoid
  exact exact_pair G L chain short dense avoid two part c proper sorted small

theorem from49 {n : Nat} (G : Graph n) (lo : 36≤n) (hi : n≤49)
    (dense : C13OddRimBudget.manuscriptFloor n≤G.edgeCount)
    (odd : ¬(relation G).Bipartite) (avoid : ¬G.ContainsCycle 13)
    (stable : StableCap (relation G) 20) (connected : (relation G).IsTwoConnected) :
    ∃ k,(k=3 ∨ (k=5 ∧ n=49)) ∧ Nonempty (Rim G k) ∧ MissingShorterOdd G k := by
  obtain ⟨k,allowed,⟨r⟩,least⟩ := C13Order47Reduction.from48 G lo hi dense odd avoid stable connected
  refine ⟨k,?_,⟨r⟩,least⟩
  rcases allowed with triangle|⟨pentagon,first⟩
  · exact Or.inl triangle
  by_cases fit : n=49
  · exact Or.inr ⟨pentagon,fit⟩
  have eq : n=48 := by omega
  subst n
  subst k
  have actual : floorAt 48≤C13OddRimBudget.manuscriptFloor 48 := by decide +kernel
  exact (excludes G r least (actual.trans dense) stable avoid connected).elim

#check @excludes
#check @from49
#print axioms excludes
#print axioms from49
end Erdos556External.C13Order48Pentagon

