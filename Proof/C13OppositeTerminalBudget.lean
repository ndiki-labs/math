module
public meta import Lean.PrivateName
import all C13OddRimOppositeContacts
import all C13HeavyMixedBudget

/-! Christian Hissibini, private. Charge contacts to at most one of the two retained terminal shores. -/
namespace Erdos556External.C13OppositeTerminalBudget

open RamseyC12 C12RimSplice C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C12ShortCircumference (relation)
open C13TerminalChain C13TerminalCutNumbers
open scoped BigOperators
set_option autoImplicit false

def rate (m u v : Nat) : Nat := max u v+1+2*(m-u-v)

open C13OddRimOppositeContacts (Opposite)

private theorem doubled (lengths : List Nat) :
    (lengths.map (fun k=>2*k)).sum=2*lengths.sum := by
  induction lengths with
  | nil => simp
  | cons k rest ih => simp [ih,Nat.mul_add]

private theorem cut_charge {n k m : Nat} {G : Graph n} {r : Rim G k} (E : Exterior G r)
    (label : Fin m ↪ Fin (n-k)) (U V : Finset (Fin m)) (apart : Disjoint U V)
    (odd : k%2=1) (large : 5≤k) (small : k≤9) (shorter : MissingShorterOdd G k)
    (avoid : ¬G.ContainsCycle 13)
    (uRoutes : C13ShortMarkedPaths.Routes (relation (E.graph.induced label label.injective)) U)
    (vRoutes : C13ShortMarkedPaths.Routes (relation (E.graph.induced label label.injective)) V)
    (opposite : Opposite (relation (E.graph.induced label label.injective)) U V) :
    (∑ i,E.contact i) ≤ 2*(n-k-m)+rate m U.card V.card := by
  classical
  have uBound := C13OddRimDoubleContacts.charge G r E label odd large (by omega) shorter avoid U uRoutes
  have vBound := C13OddRimDoubleContacts.charge G r E label odd large (by omega) shorter avoid V vRoutes
  have paid : (∑ x∈U,E.contact (label x))+(∑ x∈V,E.contact (label x))≤max U.card V.card+1 := by
    rcases C13OddRimOppositeContacts.exclusive G r E label odd large small avoid U V opposite with one|other
    · rw [Finset.sum_eq_zero one,Nat.zero_add]
      exact vBound.trans (Nat.add_le_add_right (Nat.le_max_right _ _) 1)
    · rw [Finset.sum_eq_zero other,Nat.add_zero]
      exact uBound.trans (Nat.add_le_add_right (Nat.le_max_left _ _) 1)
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
  unfold rate
  omega

theorem account {n m : Nat} {G : Graph n} {label : Fin m ↪ Fin n} {lengths : List Nat}
    (chain : Chain G m label lengths) (U V : Finset (Fin m)) (apart : Disjoint U V)
    (avoid : ¬G.ContainsCycle 13) (small : ∀ k∈lengths,k≤9)
    (uRoutes : C13ShortMarkedPaths.Routes (relation (G.induced label label.injective)) U)
    (vRoutes : C13ShortMarkedPaths.Routes (relation (G.induced label label.injective)) V)
    (opposite : Opposite (relation (G.induced label label.injective)) U V) :
    G.edgeCount≤(G.induced label label.injective).edgeCount+
      lengths.sum+crossCycles lengths+lengths.length*rate m U.card V.card := by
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
    have previous := ih U V apart (C13TerminalRemoval.lift_avoid E avoid) tailSmall uRoutes vRoutes opposite
    have across := cut_charge E label U V apart odd large (small k List.mem_cons_self)
      shorter avoid uRoutes vRoutes opposite
    have restSize := C13TerminalCharges.Chain.size rest
    have sumSize : n-k-m=lengths.sum := by omega
    change G.edgeCount≤(E.graph.induced label label.injective).edgeCount+
      (k::lengths).sum+crossCycles (k::lengths)+(k::lengths).length*rate m U.card V.card
    rw [sumSize] at across
    simp only [List.sum_cons,crossCycles,doubled,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

macro "terminalCount%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PentagonTerminalContacts name.getId))

theorem pentagon {n m : Nat} (G : Graph n) (r : Rim G 5) (L : Fin m ↪ Fin n)
    (shorter : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (clean : Disjoint (Set.range r.vertices) (Set.range L))
    (U V : Finset (Fin m)) (apart : Disjoint U V)
    (left : C13ShortMarkedPaths.Routes (relation (G.induced L L.injective)) U)
    (right : C13ShortMarkedPaths.Routes (relation (G.induced L L.injective)) V)
    (opposite : Opposite (relation (G.induced L L.injective)) U V) :
    C13PartitionEdgeLedger.directed G (C13PentagonPartitionBudget.image r.vertices)
      (C13PentagonPartitionBudget.image L) ≤ rate m U.card V.card := by
  classical
  obtain ⟨E,f,same⟩ := C13PentagonTerminalView.realize G r L shorter clean
  have left' : C13ShortMarkedPaths.Routes (relation (E.graph.induced f f.injective)) U := by
    change C13ShortMarkedPaths.Routes (relation (G.induced (f.trans E.label) (f.trans E.label).injective)) U
    rwa [same]
  have right' : C13ShortMarkedPaths.Routes (relation (E.graph.induced f f.injective)) V := by
    change C13ShortMarkedPaths.Routes (relation (G.induced (f.trans E.label) (f.trans E.label).injective)) V
    rwa [same]
  have opp' : Opposite (relation (E.graph.induced f f.injective)) U V := by
    change Opposite (relation (G.induced (f.trans E.label) (f.trans E.label).injective)) U V
    rwa [same]
  rw [(terminalCount% Erdos556External.C13PentagonTerminalContacts.count_on)]
  let R := Finset.univ \ (U∪V)
  have complete : (U∪V)∪R=Finset.univ := by
    ext x
    by_cases h : x∈U∪V <;> simp [R]
  have split : Disjoint (U∪V) R := Finset.disjoint_left.mpr (fun _ hx hr=>(Finset.mem_sdiff.mp hr).2 hx)
  have rCard := Finset.card_union_of_disjoint split
  rw [complete,Finset.card_univ,Fintype.card_fin,Finset.card_union_of_disjoint apart] at rCard
  have contact (x : Fin m) : (touches r (L x)).card=E.contact (f x) := by
    change (touches r (L x)).card=(touches r ((f.trans E.label) x)).card
    rw [same]
  simp_rw [contact]
  have rBound : (∑ x∈R,E.contact (f x))≤R.card*2 := by
    simpa using Finset.sum_le_sum (s:=R) (fun x _=>E.cap (by decide) (by decide) shorter (f x))
  have uBound := C13OddRimDoubleContacts.charge G r E f (by decide) (by decide) (by decide) shorter avoid U left'
  have vBound := C13OddRimDoubleContacts.charge G r E f (by decide) (by decide) (by decide) shorter avoid V right'
  have paid : (∑ x∈U,E.contact (f x))+(∑ x∈V,E.contact (f x))≤max U.card V.card+1 := by
    rcases C13OddRimOppositeContacts.exclusive G r E f (by decide) (by decide) (by decide) avoid U V opp' with one|other
    · rw [Finset.sum_eq_zero one,Nat.zero_add]
      exact vBound.trans (Nat.add_le_add_right (Nat.le_max_right _ _) 1)
    · rw [Finset.sum_eq_zero other,Nat.add_zero]
      exact uBound.trans (Nat.add_le_add_right (Nat.le_max_left _ _) 1)
  rw [←complete,Finset.sum_union split,Finset.sum_union apart]
  unfold rate
  omega

theorem mixed {n m p : Nat} (G : Graph n) (L : Fin m ↪ Fin n) (tail : List Nat)
    (chain : Chain G m L (List.replicate p 5++tail))
    (shorter : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13) (small : ∀ k∈tail,k≤9)
    (U V : Finset (Fin m)) (apart : Disjoint U V)
    (left : C13ShortMarkedPaths.Routes (relation (G.induced L L.injective)) U)
    (right : C13ShortMarkedPaths.Routes (relation (G.induced L L.injective)) V)
    (opposite : Opposite (relation (G.induced L L.injective)) U V) :
    G.edgeCount≤(G.induced L L.injective).edgeCount+C13HeavyMixedBudget.packing p tail+
      (p+tail.length)*rate m U.card V.card := by
  have bound := C13HeavyMixedBudget.account G L tail chain shorter avoid (rate m U.card V.card)
    (rate m U.card V.card) (fun r clean=>pentagon G r L shorter avoid clean U V apart left right opposite)
    (by
      intro u A B same actual
      let F := G.induced A A.injective
      have avoids : ¬F.ContainsCycle 13 := by
        rintro ⟨f,inj,edges⟩
        exact avoid ⟨A ∘ f,A.injective.comp inj,edges⟩
      have pull (S : Finset (Fin m)) (paths : C13ShortMarkedPaths.Routes (relation (G.induced L L.injective)) S) :
          C13ShortMarkedPaths.Routes (relation (F.induced B B.injective)) S := by
        change C13ShortMarkedPaths.Routes (relation (G.induced (B.trans A) (B.trans A).injective)) S
        rwa [same]
      have opp : Opposite (relation (F.induced B B.injective)) U V := by
        change Opposite (relation (G.induced (B.trans A) (B.trans A).injective)) U V
        rwa [same]
      have cap := account actual U V apart avoids small (pull U left) (pull V right) opp
      change F.edgeCount≤(G.induced (B.trans A) (B.trans A).injective).edgeCount+
        tail.sum+crossCycles tail+tail.length*rate m U.card V.card at cap
      rwa [same] at cap)
  rw [Nat.add_mul]
  omega

#print axioms mixed
end Erdos556External.C13OppositeTerminalBudget
