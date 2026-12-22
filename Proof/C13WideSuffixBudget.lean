module
import all C13OddRimDoubleContacts

/-! Christian Hissibini, private. Sum the strengthened terminal charge
along the remainder of an actual shortest-odd-rim deletion chain. -/
namespace Erdos556External.C13WideSuffixBudget

open RamseyC12 C12RimSplice C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C12ShortCircumference (relation)
open C13TerminalChain C13TerminalCutNumbers
open scoped BigOperators
set_option autoImplicit false

def reducedCut (m u v : Nat) : Nat := 2*m-(u-1)-(v-1)

private theorem doubled (lengths : List Nat) :
    (lengths.map (fun k=>2*k)).sum=2*lengths.sum := by
  induction lengths with
  | nil => simp
  | cons k rest ih => simp [ih,Nat.mul_add]

private theorem cut_charge {n k m : Nat} {G : Graph n} {r : Rim G k} (E : Exterior G r)
    (label : Fin m ↪ Fin (n-k)) (U V : Finset (Fin m)) (apart : Disjoint U V)
    (odd : k%2=1) (large : 5≤k) (small : k≤11) (shorter : MissingShorterOdd G k)
    (avoid : ¬G.ContainsCycle 13)
    (uRoutes : C13ShortMarkedPaths.Routes (relation (E.graph.induced label label.injective)) U)
    (vRoutes : C13ShortMarkedPaths.Routes (relation (E.graph.induced label label.injective)) V) :
    (∑ i,E.contact i) ≤ 2*(n-k-m)+reducedCut m U.card V.card := by
  classical
  have pay (W : Finset (Fin m)) (paths : C13ShortMarkedPaths.Routes
      (relation (E.graph.induced label label.injective)) W) :
      (∑ x∈W,E.contact (label x))≤2*W.card-(W.card-1) := by
    by_cases zero : W.card=0
    · rw [Finset.card_eq_zero.mp zero];simp
    have h := C13OddRimDoubleContacts.charge G r E label odd large small shorter avoid W paths
    omega
  have uBound := pay U uRoutes
  have vBound := pay V vRoutes
  let P := U.map label
  let Q := V.map label
  let R := Finset.univ \ (P∪Q)
  have pApartQ : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro z hz hq
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨v,hv,same⟩ := Finset.mem_map.mp hq
    exact Finset.disjoint_left.mp apart hu (label.injective same ▸ hv)
  have complete : (P∪Q)∪R=Finset.univ := by
    ext x
    by_cases h : x∈P∪Q <;> simp [R]
  have split : Disjoint (P∪Q) R := Finset.disjoint_left.mpr
    (fun x hx hr=>(Finset.mem_sdiff.mp hr).2 hx)
  have rCard : R.card+U.card+V.card=n-k := by
    have joined := Finset.card_union_of_disjoint pApartQ
    have all := Finset.card_union_of_disjoint split
    rw [complete,Finset.card_univ,Fintype.card_fin,joined] at all
    change n-k=(U.map label).card+(V.map label).card+R.card at all
    rw [Finset.card_map,Finset.card_map] at all
    omega
  have rBound : (∑ x∈R,E.contact x)≤R.card*2 := by
    simpa using Finset.sum_le_sum (s:=R) (fun x _=>E.cap odd large shorter x)
  have mFit : m≤n-k := by simpa using Fintype.card_le_of_injective label label.injective
  have room : U.card+V.card≤m := by
    rw [←Finset.card_union_of_disjoint apart]
    simpa using Finset.card_le_univ (U∪V)
  rw [←complete,Finset.sum_union split,Finset.sum_union pApartQ,
    show P=U.map label from rfl,show Q=V.map label from rfl,Finset.sum_map,Finset.sum_map]
  unfold reducedCut
  omega

theorem account {n m : Nat} {G : Graph n} {label : Fin m ↪ Fin n} {lengths : List Nat}
    (chain : Chain G m label lengths) (U V : Finset (Fin m)) (apart : Disjoint U V)
    (avoid : ¬G.ContainsCycle 13) (small : ∀ k∈lengths,k≤11)
    (uRoutes : C13ShortMarkedPaths.Routes (relation (G.induced label label.injective)) U)
    (vRoutes : C13ShortMarkedPaths.Routes (relation (G.induced label label.injective)) V) :
    G.edgeCount≤(G.induced label label.injective).edgeCount+
      lengths.sum+crossCycles lengths+lengths.length*reducedCut m U.card V.card := by
  induction chain with
  | @stop n G =>
    let identity := Function.Embedding.refl (Fin n)
    have same : (List.finRange n).map identity=List.finRange n := List.map_id _
    have counts := G.edgeCountIn_induced identity identity.injective (List.finRange n)
    rw [same,Graph.edgeCountIn_finRange,Graph.edgeCountIn_finRange] at counts
    simp only [List.sum_nil,crossCycles,List.length_nil,Nat.zero_mul,Nat.add_zero]
    exact counts.symm.le
  | @cut n k m G r E label lengths odd large shorter edges rest ih =>
    have tailSmall (h : Nat) (hh : h∈lengths) := small h (List.mem_cons_of_mem k hh)
    have previous := ih U V apart (C13TerminalRemoval.lift_avoid E avoid) tailSmall uRoutes vRoutes
    have across := cut_charge E label U V apart odd large (small k List.mem_cons_self)
      shorter avoid uRoutes vRoutes
    have restSize := C13TerminalCharges.Chain.size rest
    have sumSize : n-k-m=lengths.sum := by omega
    change G.edgeCount≤(E.graph.induced label label.injective).edgeCount+
      (k::lengths).sum+crossCycles (k::lengths)+(k::lengths).length*reducedCut m U.card V.card
    rw [sumSize] at across
    simp only [List.sum_cons,crossCycles,doubled,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

#print axioms account
end Erdos556External.C13WideSuffixBudget
