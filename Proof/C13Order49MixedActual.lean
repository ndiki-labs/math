module
public meta import Lean.PrivateName
import all C13Order49MixedProfiles
import all C13ColourAfterOrder49Defects

/-! Reduce the mixed order-49 terminal cuts in the actual colour block
to three heptagon branches with exact side and defect constraints. -/
namespace Erdos556External.C13Order49MixedActual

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
open C13Order49MixedProfiles
open C13Order48Profiles (leastGain least_gain)
open C13ColourAfterOrder49Defects (TerminalProfiles)
open Erdos556.OddWindows (Path)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384

macro "order49Plain%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13HeavyMixedBudget name.getId))

private theorem first_pentagon (f : Frame) (seen : f∈reachable 9 (origin 49 5)) :
    0<pentagons f := by
  have all : (reachable 9 (origin 49 5)).all (fun x=>decide (0<pentagons x))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all f seen)

private theorem initial_short {n m : Nat} {G : Graph n} {L : Fin m ↪ Fin n} {suffix : List Nat}
    (chain : Chain G m L (5::suffix)) : MissingShorterOdd G 5 := by
  cases chain
  assumption

theorem restrict {n : Nat} {G : Graph n} (T : TerminalProfiles G)
    (order : n=49) (nDense : 392≤G.edgeCount) (avoid : ¬G.ContainsCycle 13) :
    let W := T.terminal.witness.witness.witness
    W.frame.removed=[5,5] ∨
    Residue W.frame (side W.part W.c).card
      ((side W.part W.c).card*(side W.part (!W.c)).card-(G.induced W.label W.label.injective).edgeCount) := by
  classical
  subst n
  intro W
  let f := W.frame
  let L := W.label
  let m := f.left
  let J := G.induced L L.injective
  let H := relation J
  let c := W.c
  let part := W.part
  let a := (side part c).card
  let b := (side part (!c)).card
  let d := a*b-J.edgeCount
  let t := f.removed.length
  let p := pentagons f
  let suffix := tail f
  have seen : f∈reachable 9 (origin 49 5) := W.fromOrigin
  have many : 2≤f.removed.length := W.countRims
  have eFloor : f.edges≤J.edgeCount := W.dense
  have ordered : a≤b := W.sorted
  have proper := W.proper
  have stable : b≤20 := W.largest
  have chain : Chain G m L f.removed := W.chain
  obtain ⟨shape,pFit⟩ := C13Order49MixedProfiles.shape f seen
  have split : f.removed=List.replicate p 5++suffix := shape
  by_cases pure : suffix=[]
  · have eq : f.removed=List.replicate p 5 := by simpa only [pure,List.append_nil] using split
    have exactTwo := T.terminal.pureExactlyTwo p eq
    left
    rw [eq,exactTwo]
    rfl
  right
  change Residue f a d
  have posP : 0<p := first_pentagon f seen
  have first : f.removed=5::(List.replicate (p-1) 5++suffix) := by
    have expand : p=Nat.succ (p-1) := by omega
    have ripple := congrArg (fun k=>List.replicate k (5 : Nat)) expand
    rw [split,ripple,List.replicate_succ,List.cons_append]
  have short := initial_short (first ▸ chain)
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
  have actual : Chain G m L (List.replicate p 5++suffix) := split ▸ chain
  have splitCount : t=p+suffix.length := by rw [show t=f.removed.length from rfl,split];simp
  have preliminary := C13Order49MixedLedger.coarse G L suffix actual short avoid
  change G.edgeCount≤J.edgeCount+C13Order49MixedLedger.packing p suffix+(p+suffix.length)*(2*m) at preliminary
  rw [←splitCount,e] at preliminary
  have coarseD : 392+d≤raw f a b := by
    change 392+d≤a*b+C13Order49MixedLedger.packing p suffix+t*(2*m)
    have dFit : d≤a*b := Nat.sub_le _ _
    omega
  have sizeD : d≤a*b-f.edges := Nat.sub_le_sub_left eFloor _
  obtain ⟨⟨nonempty,smallTail⟩,profile⟩ := row f seen many pure a b sides ordered stable (by omega)
    (by omega : 392≤raw f a b)
  have windows : 4*m<a*b-d→392≤common f a b d-2*p := by
    intro h
    rw [←e] at h
    obtain ⟨W⟩ := C13TwoTerminalWindows.recruit J part proper h
    have filled := C13Order49MixedLedger.account G L suffix actual short avoid (2*m-2) (2*m)
      (fun R clean=>C13TwoTerminalWindows.charge G R L short avoid clean W)
      ((order49Plain% Erdos556External.C13HeavyMixedBudget.plain_suffix) G L suffix)
    change G.edgeCount≤J.edgeCount+C13Order49MixedLedger.packing p suffix+p*(2*m-2)+suffix.length*(2*m) at filled
    have np : 1≤m := by omega
    have eq : p*(2*m-2)+2*p=p*(2*m) := by
      rw [Nat.mul_comm 2 p,←Nat.mul_add,Nat.sub_add_cancel (by omega : 2≤2*m)]
    have bundle : p*(2*m)+suffix.length*(2*m)=t*(2*m) := by rw [splitCount,Nat.add_mul]
    change 392≤a*b-d+C13Order49MixedLedger.packing p suffix+t*(2*m)-2*p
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
    have first := Nat.sub_le_sub_right (Nat.sub_le_sub_left gainU (2*m)) (V.card-1)
    exact h.trans (first.trans (Nat.sub_le_sub_left gainV _))
  have prescribedBound := C13Order49MixedLedger.account G L suffix actual short avoid budget (2*m) precision
    ((order49Plain% Erdos556External.C13HeavyMixedBudget.plain_suffix) G L suffix)
  have shore : 392≤prescribed f a b d := by
    change _≤a*b-d+C13Order49MixedLedger.packing p suffix+p*budget+suffix.length*(2*m)
    change G.edgeCount≤J.edgeCount+C13Order49MixedLedger.packing p suffix+p*budget+suffix.length*(2*m) at prescribedBound
    rw [e] at prescribedBound
    exact nDense.trans prescribedBound
  let q := C13Order48PathOrders.order a b J.edgeCount
  obtain ⟨walk⟩ : Nonempty (Path H.Adj q) := C13Order48PathOrders.recruit J part c proper ordered nonempty
  have qSize : q≤m := by simpa using Fintype.card_le_of_injective walk.vertex walk.injective
  have mSize : m≤49 := by simpa using Fintype.card_le_of_injective L L.injective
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
  have gain : 784+leastGain p q≤
      2*(a*b-d)+C13LateMixedBudget.packingTwice p suffix+4*(m*t) := by
    change _≤2*J.edgeCount+C13LateMixedBudget.packingTwice p suffix+4*(m*(p+suffix.length)) at combined
    rw [e,←splitCount] at combined
    unfold C13Order48Profiles.gain at best
    omega
  have qEq : q=C13Order48PathOrders.order a b (a*b-d) := by unfold q;rw [e]
  rw [qEq] at gain
  have outcome := profile d sizeD coarseD (by rw [←qEq];omega) windows shore gain
  rcases outcome with allowed|⟨ample,lowMarked⟩
  · rcases allowed with final|⟨cross,tag,check⟩
    · exact final
    exfalso
    have sidesReady := of_decide_eq_true (Bool.and_eq_true_iff.mp check).1
    obtain ⟨u,v,hu,hv,debit,recruit⟩ := C13LateOppositeRoutes.recruitment G L part c proper
      5 (tag.val+3) sidesReady.1 sidesReady.2
    obtain ⟨ready,close⟩ := C13Order49MixedProfiles.cross f a b d u v tag check hu hv debit
    obtain ⟨W,Z,wCount,zCount,apart,wPaths,zPaths,opp⟩ := recruit ready
    have tailShort : ∀ k∈suffix,k≤9 := by
      intro k hk
      exact of_decide_eq_true (List.all_eq_true.mp cross k hk)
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
  have bound := C13Order49MixedLedger.same_shores G L suffix actual
    (fun j hj=>of_decide_eq_true (List.all_eq_true.mp smallTail j hj)) short avoid W Z
    (opposite_disjoint part c wSub zSub) wRoutes zRoutes
  rw [←splitCount,e] at bound
  unfold C13WideSuffixBudget.reducedCut at bound
  rw [gainW,gainZ] at bound
  exact (Nat.not_lt_of_ge (nDense.trans bound)) (lowMarked u v uOK vOK paid)

#print axioms restrict
end Erdos556External.C13Order49MixedActual
