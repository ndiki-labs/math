module
import all C13TerminalSafe

/-! Christian Hissibini, private. Account for every edge of the
actual cut chain. Charge a cross-cycle edge at its earlier removal
and use the shore-specific anchor bound only on the terminal cut. -/
namespace Erdos556External.C13TerminalCharges

open RamseyC12 C12RimSplice C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C12ShortCircumference (relation)
open C13TerminalChain C13TerminalSafe C13TerminalCutNumbers
open scoped BigOperators
set_option autoImplicit false

def shoreCharge (m u v : Nat) : Nat :=
  m+(m-u-v)+(if u=1 then 1 else 0)+(if v=1 then 1 else 0)

theorem Chain.size {n m : Nat} {G : Graph n} {label : Fin m ↪ Fin n} {lengths : List Nat}
    (chain : Chain G m label lengths) : n=m+lengths.sum := by
  induction chain with
  | stop => simp
  | @cut n k m G r E label lengths odd large shorter edges rest ih =>
    have fits : k≤n := by simpa using Fintype.card_le_of_injective r.vertices r.vertices.injective
    simp only [List.sum_cons]
    omega

private theorem doubled (lengths : List Nat) :
    (lengths.map (fun k=>2*k)).sum=2*lengths.sum := by
  induction lengths with
  | nil => simp
  | cons k rest ih => simp [ih,Nat.mul_add]

private theorem cut_charge {n k m : Nat} {G : Graph n} {r : Rim G k} (E : Exterior G r)
    (label : Fin m ↪ Fin (n-k)) (U V : Finset (Fin m)) (apart : Disjoint U V)
    (odd : k%2=1) (large : 5≤k) (small : k≤11) (shorter : MissingShorterOdd G k)
    (avoid : ¬G.ContainsCycle 13)
    (uRoutes : Routes (relation (E.graph.induced label label.injective)) U [k])
    (vRoutes : Routes (relation (E.graph.induced label label.injective)) V [k]) :
    (∑ i,E.contact i) ≤ 2*(n-k-m)+shoreCharge m U.card V.card := by
  classical
  obtain ⟨_,_,_,uBound⟩ := C13TerminalRimContacts.good_shore G r E label odd large small
    shorter avoid U (uRoutes k List.mem_cons_self)
  obtain ⟨_,_,_,vBound⟩ := C13TerminalRimContacts.good_shore G r E label odd large small
    shorter avoid V (vRoutes k List.mem_cons_self)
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
    by_cases h : x∈P∪Q <;> simp [R,h]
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
  unfold shoreCharge
  omega

theorem account {n m : Nat} {G : Graph n} {label : Fin m ↪ Fin n} {lengths : List Nat}
    (chain : Chain G m label lengths) (U V : Finset (Fin m)) (apart : Disjoint U V)
    (avoid : ¬G.ContainsCycle 13) (small : ∀ k∈lengths,k≤11)
    (uRoutes : Routes (relation (G.induced label label.injective)) U lengths)
    (vRoutes : Routes (relation (G.induced label label.injective)) V lengths) :
    G.edgeCount≤(G.induced label label.injective).edgeCount+
      lengths.sum+crossCycles lengths+lengths.length*shoreCharge m U.card V.card := by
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
    have tailU : Routes (relation (E.graph.induced label label.injective)) U lengths :=
      fun h hh=>uRoutes h (List.mem_cons_of_mem k hh)
    have tailV : Routes (relation (E.graph.induced label label.injective)) V lengths :=
      fun h hh=>vRoutes h (List.mem_cons_of_mem k hh)
    have layerU : Routes (relation (E.graph.induced label label.injective)) U [k] := by
      intro h hh
      have eq : h=k := List.mem_singleton.mp hh
      rw [eq]
      exact uRoutes k List.mem_cons_self
    have layerV : Routes (relation (E.graph.induced label label.injective)) V [k] := by
      intro h hh
      have eq : h=k := List.mem_singleton.mp hh
      rw [eq]
      exact vRoutes k List.mem_cons_self
    have previous := ih U V apart (C13TerminalRemoval.lift_avoid E avoid) tailSmall tailU tailV
    have across := cut_charge E label U V apart odd large (small k List.mem_cons_self)
      shorter avoid layerU layerV
    have restSize := Chain.size rest
    have sumSize : n-k-m=lengths.sum := by omega
    change G.edgeCount≤(E.graph.induced label label.injective).edgeCount+
      (k::lengths).sum+crossCycles (k::lengths)+(k::lengths).length*shoreCharge m U.card V.card
    rw [sumSize] at across
    simp only [List.sum_cons,crossCycles,doubled,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

set_option pp.fullNames true in
#check @account
#print axioms account

end Erdos556External.C13TerminalCharges
