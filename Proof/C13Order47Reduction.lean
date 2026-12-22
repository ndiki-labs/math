module
public meta import Lean.PrivateName
import all C13Order47TwoNumbers
import all C13Order47PureFinishes
import all C13Order47Boundary
import all C13Order47PureRemainder
import all C13DenseRimFrom47

/-! Christian Hissibini, private. Exclude the shortest pentagon in the
two-connected block at order 47. -/
namespace Erdos556External.C13Order47Reduction

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation edge_count)
open C13BipartiteDefects (side size_sum oriented)
open C13PentagonPartitionBudget (image block)
open C13PartitionEdgeLedger (directed)
open C13RimCutContacts (count)
open C13Order47AttachmentSums (charge)
open C13Order47TwoNumbers
open C13BipartiteBlock (StableCap)
open C13TerminalCutNumbers (floorAt)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "countTerminal47%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PentagonTerminalContacts name.getId))

private theorem sum_two (f : Fin 2→Nat) : (∑ i,f i)=f 0+f 1 := by
  have both : (Finset.univ : Finset (Fin 2))={0,1} := by decide +kernel
  rw [both,Finset.sum_insert (by decide : (0 : Fin 2)∉({1} : Finset (Fin 2))),Finset.sum_singleton]

private noncomputable local instance {i : Type} [Fintype i] : Fintype (Option i) :=
  C13PentagonPartitionBudget.optionFintype

private theorem two {m : Nat} (G : Graph 47) (L : Fin m ↪ Fin 47)
    (chain : C13TerminalChain.Chain G m L (List.replicate 2 5))
    (short : MissingShorterOdd G 5) (dense : 389≤G.edgeCount) (avoid : ¬G.ContainsCycle 13)
    (connected : (relation G).IsTwoConnected)
    (part : Fin m→Bool) (c : Bool) (proper : ∀ x y,(relation (G.induced L L.injective)).Adj x y→part x≠part y)
    (order : (side part c).card≤(side part (!c)).card) (small : (side part (!c)).card≤20) : False := by
  classical
  obtain ⟨F,apart,clean,cover⟩ := C13PentagonPartitionBudget.realize chain
  let P := F 0
  let Q := F 1
  have pq : Disjoint (Set.range P.vertices) (Set.range Q.vertices) := apart (by decide)
  let H := G.induced L L.injective
  let a := (side part c).card
  let b := (side part (!c)).card
  let d := a*b-H.edgeCount
  have hSize := C13TerminalCharges.Chain.size chain
  change 47=m+10 at hSize
  have mSize : m=37 := by omega
  have sides : a+b=37 := (size_sum part c).trans mSize
  change a≤b at order
  change b≤20 at small
  have shape : shores a b := by unfold shores;omega
  have aMin : 17≤a := by omega
  have bMin : 19≤b := by omega
  have hEdge : (relation H).edgeCount=H.edgeCount := edge_count _
  have capacity := oriented (relation H) part proper c
  rw [hEdge] at capacity
  change H.edgeCount+_=a*b at capacity
  have e : H.edgeCount=a*b-d := by dsimp [d];omega
  let s := count P Q
  have capS : s≤10 := by
    have h := C13PentagonCutMatching.count_at_most_ten G P Q short pq
    rwa [←C13PartitionEdgeLedger.rim_cross,C13RimCutContacts.cut] at h
  let k := if s=0 then 0 else if s=1 then 1 else 10
  have kCases : (k=0 ∧ s=0) ∨ (k=1 ∧ s=1) ∨ (k=10 ∧ 2≤s) := by
    by_cases z : s=0
    · exact Or.inl ⟨by simp [k,z],z⟩
    by_cases o : s=1
    · exact Or.inr (Or.inl ⟨by simp [k,o],o⟩)
    exact Or.inr (Or.inr ⟨by simp [k,z,o],by omega⟩)
  have kForm : cuts k := kCases.elim (fun h=>Or.inl h.1) (fun h=>Or.inr (h.imp And.left And.left))
  have sk : s≤k := by rcases kCases with h|h|h <;> omega
  have k0 : k=0 ↔ s=0 := by rcases kCases with h|h|h <;> omega
  have k2 : 2≤k → 2≤s := by rcases kCases with h|h|h <;> omega
  have ledger := C13Order47PureLedger.actual_partition G F L short @apart clean cover
  have cross : (∑ i : Fin 2,∑ j∈Finset.univ.erase i,count (F i) (F j))=2*s := by
    rw [sum_two]
    have only0 : (Finset.univ.erase (0 : Fin 2))={1} := by decide +kernel
    have only1 : (Finset.univ.erase (1 : Fin 2))={0} := by decide +kernel
    rw [only0,only1,Finset.sum_singleton,Finset.sum_singleton,C13RimCutContacts.symmetric (F 1) (F 0)]
    change s+s=2*s
    omega
  rw [cross,sum_two] at ledger
  change 2*G.edgeCount≤2*H.edgeCount+20+2*s+
    2*(directed G (image P.vertices) (image L)+directed G (image Q.vertices) (image L)) at ledger
  have ledgerTerm : G.edgeCount≤plain a b d k+(∑ x,(charge P L x+charge Q L x)) := by
    rw [(countTerminal47% Erdos556External.C13PentagonTerminalContacts.count_on),
      (countTerminal47% Erdos556External.C13PentagonTerminalContacts.count_on)] at ledger
    change 2*G.edgeCount≤2*H.edgeCount+20+2*s+2*((∑ x,charge P L x)+(∑ x,charge Q L x)) at ledger
    rw [Finset.sum_add_distrib]
    unfold plain
    omega
  have take (rate : Nat)
      (bound : ∀ R : Rim G 5,Disjoint (Set.range R.vertices) (Set.range L)→
        directed G (image R.vertices) (image L)≤rate) :
      G.edgeCount≤plain a b d k+2*rate := by
    have p := bound P (clean 0)
    have q := bound Q (clean 1)
    unfold plain
    omega
  have coarse := take (2*m) (fun r clean=>C13PentagonTerminalContacts.coarse G r L short clean)
  have kLe : k≤10 := by rcases kForm with h|h|h <;> omega
  unfold plain at coarse
  have enoughWindows : 4*m<H.edgeCount := by omega
  have productCap : a*b≤342 := by
    rcases shape with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] <;> decide
  have dFit : d≤122 := by dsimp [d] at e ⊢;omega
  obtain ⟨W⟩ := C13TwoTerminalWindows.recruit H part proper enoughWindows
  have win := take (2*m-2) (fun r clean=>C13TwoTerminalWindows.charge G r L short avoid clean W)
  have windowTo : 389≤plain a b d k+144 := by omega
  obtain ⟨p,q,pFit,qFit,paid,mark⟩ := C13Order47PureFinishes.same G L part c proper
    (by omega : 4≤a) (by omega : 4≤b) short avoid
  have saved := take _ mark
  change G.edgeCount≤plain a b d k+2*(2*m-C13Order45PureNumbers.saving a b p d-
    C13Order45PureNumbers.saving b a q d) at saved
  rw [show 2*m=74 by omega] at saved
  have markTo : 389≤marked a b d k p q := dense.trans saved
  obtain ⟨AH,AL,ALfit,AHfit,APaid,ARows⟩ := C13Order47TwoShoreBudget.shore G P Q L pq
    (clean 0) (clean 1) short avoid part c proper (by omega : 5≤b) k k0
  obtain ⟨BH,BL,BLfit,BHfit,BPaid,BRows⟩ := C13Order47TwoShoreBudget.shore G P Q L pq
    (clean 0) (clean 1) short avoid part (!c) proper (by rw [Bool.not_not]; exact (by omega : 5≤a)) k k0
  rw [Bool.not_not] at BPaid
  change rowFloor a BH BL k≤b*a-H.edgeCount at BPaid
  rw [Nat.mul_comm b a] at BPaid
  have topA := row_bound a b d k AH AL AHfit ALfit APaid
  have topB := row_bound b a d k BH BL BHfit BLfit BPaid
  have leftRows := ARows.trans topA
  have rightRows := BRows.trans topB
  have coverShore : side part c∪side part (!c)=Finset.univ := by
    ext x
    rw [Finset.mem_union,C13BipartiteDefects.member,C13BipartiteDefects.member]
    cases hx : part x <;> cases c <;> simp
  have apartShore := C13Order46ShoreRoutes.opposite_disjoint part c
    (Finset.Subset.refl (side part c)) (Finset.Subset.refl (side part (!c)))
  have whole := Finset.sum_union (f:=fun x=>charge P L x+charge Q L x) apartShore
  rw [coverShore] at whole
  rw [whole] at ledgerTerm
  have rowsTo : 389≤plain a b d k+rowMax a b d k+rowMax b a d k := by omega
  have domain := phase_one a b d k p q shape kForm dFit pFit qFit paid markTo windowTo rowsTo
  by_cases low : d≤23
  · obtain ⟨u,v,_,_,debit,lowSum⟩ := C13Order47TwoLowBudget.low G P Q L pq
      (clean 0) (clean 1) short avoid part c proper aMin bMin low k k0 k2
    rw [←whole] at ledgerTerm
    change (∑ x,(charge P L x+charge Q L x))≤C13Order47TwoLowBudget.lowCap a b u v k at lowSum
    have h := boundary a b d u v k shape kForm low debit (by omega)
    have bSize (z : Bool) : (side part z).card+(side part (!z)).card=37 :=
      (size_sum part z).trans mSize
    have choice (z : Bool) : z=c ∨ z= !c := by cases z <;> cases c <;> decide
    have bSmall (z : Bool) : (side part z).card≤20 := by
      rcases choice z with rfl|rfl
      · exact order.trans small
      exact small
    have bNear (z : Bool) :
        (side part z).card*(side part (!z)).card-(relation H).edgeCount≤1 := by
      rw [hEdge]
      rcases choice z with rfl|rfl
      · exact h.1
      rw [Bool.not_not]
      change b*a-H.edgeCount≤1
      rw [Nat.mul_comm b a]
      exact h.1
    exact C13Order47Boundary.excludes G L short avoid dense connected F @apart clean cover
      (by change s≤1;omega) part bSize bSmall proper bNear
  obtain ⟨cutZero,fit⟩ := domain.resolve_left low
  obtain ⟨u,v,_,_,debit,opp⟩ := C13Order47OppositeCharge.charge G L part c proper 7 6
    (by omega : 7≤b) (by omega : 6≤a)
  obtain ⟨ready,closed⟩ := middle a b d u v shape (by omega) fit debit
  have over := take _ (fun R cleanR=>opp ready R cleanR short avoid)
  rw [congrArg (fun m=>C13OppositeTerminalBudget.rate m (a-u) (b-v)) mSize,cutZero] at over
  omega

theorem excludes (G : Graph 47) (r : Rim G 5)
    (short : MissingShorterOdd G 5) (dense : floorAt 47≤G.edgeCount)
    (stable : StableCap (relation G) 20) (avoid : ¬G.ContainsCycle 13)
    (connected : (relation G).IsTwoConnected) : False := by
  obtain ⟨t,m,L,part,c,lower,upper,chain,proper,order,cap,_⟩ :=
    C13Order47PureRemainder.recruit G r short dense stable avoid
  by_cases exactlyTwo : t=2
  · subst t
    exact two G L chain short dense avoid connected part c proper order cap
  exact C13Order47PureFinishes.many G L chain (by omega) upper short dense avoid part c proper order cap

theorem from48 {n : Nat} (G : Graph n) (lo : 36≤n) (hi : n≤49)
    (dense : C13OddRimBudget.manuscriptFloor n≤G.edgeCount)
    (odd : ¬(relation G).Bipartite) (avoid : ¬G.ContainsCycle 13)
    (stable : StableCap (relation G) 20) (connected : (relation G).IsTwoConnected) :
    ∃ k,(k=3 ∨ (k=5 ∧ 48≤n)) ∧ Nonempty (Rim G k) ∧ MissingShorterOdd G k := by
  obtain ⟨k,allowed,⟨r⟩,least⟩ := C13DenseRimFrom47.remaining G lo hi dense odd avoid stable
  refine ⟨k,?_,⟨r⟩,least⟩
  rcases allowed with triangle|⟨pentagon,first⟩
  · exact Or.inl triangle
  by_cases fit : 48≤n
  · exact Or.inr ⟨pentagon,fit⟩
  have eq : n=47 := by omega
  subst n
  subst k
  have actual : floorAt 47≤C13OddRimBudget.manuscriptFloor 47 := by decide +kernel
  exact (excludes G r least (actual.trans dense) stable avoid connected).elim

set_option pp.fullNames true in
#check @excludes
set_option pp.fullNames true in
#check @from48
#print axioms excludes
#print axioms from48
end Erdos556External.C13Order47Reduction

