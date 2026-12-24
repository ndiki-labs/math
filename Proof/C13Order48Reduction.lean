module
public meta import Lean.PrivateName
import all C13Order48Profiles
import all C13LatePentagonChain

/-! Christian Hissibini, private. On the physical order-48 block,
exclude every terminal removal profile except the two-pentagon cut. -/
namespace Erdos556External.C13Order48Reduction

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C12ShortCircumference (relation edge_count)
open C13TerminalChain C13TerminalCutNumbers
open C13BipartiteBlock (StableCap)
open C13BipartiteDefects (side size_sum oriented independent defects)
open C13TerminalMarking (weak bills)
open C13Order46ShoreRoutes (floor select opposite_disjoint)
open C13Order44PureNumbers (sidesDebt low)
open C13Order46Numbers (pentagons tail)
open C13PentagonPartitionBudget (image)
open C13PartitionEdgeLedger (directed)
open C13Order48Profiles
open Erdos556.OddWindows (Path)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "order48Plain%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13HeavyMixedBudget name.getId))

set_option maxHeartbeats 0 in
theorem twoPentagons (G : Graph 48) (r : Rim G 5)
    (short : MissingShorterOdd G 5) (dense : floorAt 48≤G.edgeCount)
    (stable : StableCap (relation G) 20) (avoid : ¬G.ContainsCycle 13) :
    ∃ m : Nat,∃ L : Fin m ↪ Fin 48,∃ part : Fin m→Bool,∃ c : Bool,
      Chain G m L [5,5] ∧
      (∀ x y,(relation (G.induced L L.injective)).Adj x y→part x≠part y) ∧
      (side part c).card≤(side part (!c)).card ∧ (side part (!c)).card≤20 := by
  classical
  obtain ⟨E,f,remaining,trail,ledger,rest,seq,seen,many,edgeFloor,endBipartite⟩ :=
    C13LatePentagonChain.recruit G r (by decide) (by decide) short dense stable avoid
  let L := remaining.trans E.label
  let m := f.left
  let J := G.induced L L.injective
  let H := relation J
  have chain : Chain G m L f.removed := seq.symm ▸ Chain.cut E (by decide) (by decide) short ledger rest
  have eFloor : f.edges≤J.edgeCount := edgeFloor
  obtain ⟨part,proper⟩ := endBipartite
  have cap (c : Bool) : (side part c).card≤20 := by
    have h := stable ((side part c).map L) (by
      intro x hx y hy edge
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
      exact independent H part proper c i hi j hj edge)
    simpa using h
  obtain ⟨c,ordered⟩ : ∃ c : Bool,(side part c).card≤(side part (!c)).card := by
    by_cases h : (side part false).card≤(side part true).card
    · exact ⟨false,h⟩
    exact ⟨true,by simpa using Nat.le_of_lt (Nat.lt_of_not_ge h)⟩
  let a := (side part c).card
  let b := (side part (!c)).card
  let d := a*b-J.edgeCount
  let t := f.removed.length
  let p := pentagons f
  let suffix := tail f
  have nDense : 391≤G.edgeCount := dense
  have sides : a+b=m := size_sum part c
  have hEdge : H.edgeCount=J.edgeCount := edge_count _
  have left := oriented H part proper c
  rw [hEdge] at left
  change J.edgeCount+(∑ x∈side part c,(defects H part c x).card)=a*b at left
  have right := oriented H part proper (!c)
  rw [Bool.not_not,hEdge] at right
  change J.edgeCount+(∑ x∈side part (!c),(defects H part (!c) x).card)=b*a at right
  rw [Nat.mul_comm b a] at right
  have e : J.edgeCount=a*b-d := by dsimp [d];omega
  have billsA : (∑ x∈side part c,(defects H part c x).card)≤d := by dsimp [d];omega
  have billsB : (∑ x∈side part (!c),(defects H part (!c) x).card)≤d := by dsimp [d];omega
  obtain ⟨shape,pFit⟩ := C13Order48Profiles.shape f seen
  have split : f.removed=List.replicate p 5++suffix := shape
  have actual : Chain G m L (List.replicate p 5++suffix) := split ▸ chain
  have splitCount : t=p+suffix.length := by rw [show t=f.removed.length from rfl,split];simp
  have preliminary := C13Order47MixedLedger.coarse G L suffix actual short avoid
  change G.edgeCount≤J.edgeCount+C13Order47MixedLedger.packing p suffix+(p+suffix.length)*(2*m) at preliminary
  rw [←splitCount,e] at preliminary
  have coarseD : 391+d≤raw f a b := by
    change 391+d≤a*b+C13Order47MixedLedger.packing p suffix+t*(2*m)
    have dFit : d≤a*b := Nat.sub_le _ _
    omega
  have sizeD : d≤a*b-f.edges := Nat.sub_le_sub_left eFloor _
  obtain ⟨⟨nonempty,smallTail⟩,profile⟩ := row f seen many a b sides ordered (cap (!c)) (by omega)
    (by omega : 391≤raw f a b)
  have windows : 4*m<a*b-d→391≤common f a b d-2*p := by
    intro h
    rw [←e] at h
    obtain ⟨W⟩ := C13TwoTerminalWindows.recruit J part proper h
    have filled := C13Order47MixedLedger.account G L suffix actual short avoid (2*m-2) (2*m)
      (fun R clean=>C13TwoTerminalWindows.charge G R L short avoid clean W)
      ((order48Plain% Erdos556External.C13HeavyMixedBudget.plain_suffix) G L suffix)
    change G.edgeCount≤J.edgeCount+C13Order47MixedLedger.packing p suffix+p*(2*m-2)+suffix.length*(2*m) at filled
    have np : 1≤m := by omega
    have eq : p*(2*m-2)+2*p=p*(2*m) := by
      rw [Nat.mul_comm 2 p,←Nat.mul_add,Nat.sub_add_cancel (by omega : 2≤2*m)]
    have bundle : p*(2*m)+suffix.length*(2*m)=t*(2*m) := by rw [splitCount,Nat.add_mul]
    change 391≤a*b-d+C13Order47MixedLedger.packing p suffix+t*(2*m)-2*p
    omega
  obtain ⟨U,uSub,uRoutes,uGain⟩ := C13Order48ShoreSaving.select H part c d billsA
  obtain ⟨V,vSub,vRoutes,vGain⟩ := C13Order48ShoreSaving.select H part (!c) d billsB
  have gainU : C13Order48ShoreSaving.saving a b d≤U.card-1 := uGain
  have gainV : C13Order48ShoreSaving.saving b a d≤V.card-1 := by
    simpa only [Bool.not_not] using vGain
  have apartShore := opposite_disjoint part c uSub vSub
  let budget := 2*m-C13Order48ShoreSaving.saving a b d-C13Order48ShoreSaving.saving b a d
  have precision (R : Rim G 5) (clean : Disjoint (Set.range R.vertices) (Set.range L)) :
      directed G (image R.vertices) (image L)≤budget := by
    have h := C13PurePentagonBudget.cut G R L short avoid clean U V apartShore
      (fun x hx y hy ne=>uRoutes hx hy ne) (fun x hx y hy ne=>vRoutes hx hy ne)
    exact h.trans (by dsimp [budget];omega)
  have prescribedBound := C13Order47MixedLedger.account G L suffix actual short avoid budget (2*m) precision
    ((order48Plain% Erdos556External.C13HeavyMixedBudget.plain_suffix) G L suffix)
  have shore : 391≤prescribed f a b d := by
    change _≤a*b-d+C13Order47MixedLedger.packing p suffix+p*budget+suffix.length*(2*m)
    change G.edgeCount≤J.edgeCount+C13Order47MixedLedger.packing p suffix+p*budget+suffix.length*(2*m) at prescribedBound
    rw [e] at prescribedBound
    exact nDense.trans prescribedBound
  let q := C13Order48PathOrders.order a b J.edgeCount
  obtain ⟨walk⟩ : Nonempty (Path H.Adj q) := C13Order48PathOrders.recruit J part c proper ordered nonempty
  have qSize : q≤m := by simpa using Fintype.card_le_of_injective walk.vertex walk.injective
  have mSize : m≤48 := by simpa using Fintype.card_le_of_injective L L.injective
  have qPositive : 0<q := by
    unfold q C13Order48PathOrders.order
    split
    · omega
    have lower (xs : List Nat) (s : Nat) : s≤xs.foldl max s := by
      induction xs generalizing s with
      | nil => rfl
      | cons x rest ih => exact (Nat.le_max_left s x).trans (ih _)
    exact Nat.lt_of_lt_of_le (by decide) (lower _ _)
  obtain ⟨u,v,i,uFit,vFit,iu,iv,united,combined⟩ :=
    C13LateMixedBudget.account G L suffix actual pFit short avoid walk qPositive (by omega)
  have best := least_gain p q u v i uFit vFit iu iv united
  have gain : 782+leastGain p q≤
      2*(a*b-d)+C13LateMixedBudget.packingTwice p suffix+4*(m*t) := by
    change _≤2*J.edgeCount+C13LateMixedBudget.packingTwice p suffix+4*(m*(p+suffix.length)) at combined
    rw [e,←splitCount] at combined
    unfold C13Order48Profiles.gain at best
    omega
  have qEq : q=C13Order48PathOrders.order a b (a*b-d) := by unfold q;rw [e]
  rw [qEq] at gain
  have outcome := profile d sizeD coarseD (by rw [←qEq];omega) windows shore gain
  rcases outcome with done|⟨ample,lowMarked⟩
  · rcases done with two|four|⟨cross,hb,ha,check⟩
    · exact ⟨m,L,part,c,two ▸ chain,proper,ordered,cap (!c)⟩
    · exfalso
      have aEq : a=11 := four.2.1
      have bEq : b=17 := four.2.2.1
      have dEq : d=52 := four.2.2.2
      have tEq : p=4 ∧ suffix=[]:= by dsimp [p,suffix,pentagons,tail];rw [four.1];decide
      obtain ⟨W,wSub,wRoutes,wGain⟩ := C13Order48ShoreSaving.last_four H part (!c) bEq
        (by rwa [Bool.not_not]) (billsB.trans (Nat.le_of_eq dEq))
      have emptyRoutes : C13PurePentagonBudget.Paths H (∅ : Finset (Fin m)) :=
        fun x hx _ _ _=>False.elim (Finset.notMem_empty _ hx)
      have bound := C13Order47MixedLedger.account G L suffix actual short avoid (2*m-9) (2*m)
        (fun R clean=>by
          have charge := C13PurePentagonBudget.cut G R L short avoid clean ∅ W (by simp)
            emptyRoutes (fun x hx y hy ne=>wRoutes hx hy ne)
          exact charge.trans (by simp;omega))
        ((order48Plain% Erdos556External.C13HeavyMixedBudget.plain_suffix) G L suffix)
      have mEq : m=28 := by omega
      obtain ⟨pEq,suffixEq⟩ := tEq
      rw [pEq,suffixEq,show 2*m=56 by omega] at bound
      have packed : C13Order47MixedLedger.packing 4 []=64 := by decide +kernel
      rw [packed] at bound
      have cost : J.edgeCount=135 := by rw [e,aEq,bEq,dEq]
      change G.edgeCount≤J.edgeCount+64+4*(56-9)+0*56 at bound
      omega
    exfalso
    obtain ⟨u,v,hu,hv,debit,recruit⟩ := C13LateOppositeRoutes.recruitment G L part c proper
      5 (tol f) hb ha
    obtain ⟨ready,close⟩ := C13Order48Profiles.cross f a b d u v check hu hv debit
    obtain ⟨W,Z,wCount,zCount,apart,wPaths,zPaths,opp⟩ := recruit ready
    have tailShort : ∀ k∈suffix,k≤9 := by
      rcases cross with eq|eq|eq <;> simp [suffix,tail,pentagons,eq]
    have covered := C13OppositeTerminalBudget.mixed G L suffix actual short avoid tailShort
      W Z apart wPaths zPaths opp
    rw [wCount,zCount,←splitCount,e] at covered
    change G.edgeCount≤a*b-d+C13HeavyMixedBudget.packing p suffix+
      f.removed.length*C13OppositeTerminalBudget.rate f.left (a-u) (b-v) at covered
    exact (Nat.not_lt_of_ge (nDense.trans covered)) close
  exfalso
  let u := (weak H part c (floor b)).card
  let v := (weak H part (!c) (floor a)).card
  have uOK : u≤a := Finset.card_le_card (Finset.filter_subset _ _)
  have vOK : v≤b := Finset.card_le_card (Finset.filter_subset _ _)
  have paid := bills H part proper c (floor b) (floor a) (Nat.sub_le _ _) (Nat.sub_le _ _)
  change max (max (u*(b-floor b+1)) (v*(a-floor a+1)))
    (u*(b-floor b+1)+v*(a-floor a+1)-u*v)≤a*b-H.edgeCount at paid
  have equiv (s : Nat) : s-floor s+1=low s := by change s-(s-(s-4)/2)+1=(s-4)/2+1;omega
  rw [equiv,equiv,hEdge] at paid
  obtain ⟨W,wSub,wRoutes,wGain⟩ := select H part c d (ample.trans ordered) billsA
  obtain ⟨Z,zSub,zRoutes,zGain⟩ := select H part (!c) d (by simpa only [Bool.not_not] using ample) billsB
  have gainW : W.card-1=C13Order45PureNumbers.saving a b u d := wGain
  have gainZ : Z.card-1=C13Order45PureNumbers.saving b a v d := by simpa only [Bool.not_not] using zGain
  have bound := C13Order47MixedLedger.same_shores G L suffix actual
    (fun j hj=>of_decide_eq_true (List.all_eq_true.mp smallTail j hj)) short avoid W Z
    (opposite_disjoint part c wSub zSub) wRoutes zRoutes
  rw [←splitCount,e] at bound
  unfold C13WideSuffixBudget.reducedCut at bound
  rw [gainW,gainZ] at bound
  exact (Nat.not_lt_of_ge (nDense.trans bound)) (lowMarked u v uOK vOK paid)

#print axioms twoPentagons
end Erdos556External.C13Order48Reduction

