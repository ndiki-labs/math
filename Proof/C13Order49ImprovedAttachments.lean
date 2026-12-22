module
public meta import Lean.PrivateName
import all C13Order49ImprovedShore
import all C13Order49MixedLedger

/-! Improve the physical contact budget when the same-side returns need
only the even lengths four through eight. -/
namespace Erdos556External.C13Order49ImprovedAttachments

open RamseyC12 C12RimSplice C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C12ShortCircumference (relation)
open C13TerminalChain C13TerminalCutNumbers
open scoped BigOperators
set_option autoImplicit false

open RamseyC9 (cycleStep)
open C13Order49ImprovedShore (Routes)
open C13WideSuffixBudget (reducedCut)
open C13PentagonPartitionBudget (image)
open C13PartitionEdgeLedger (directed)

macro "oldDoubleContact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13OddRimDoubleContacts name.getId))

private theorem closes {n k : Nat} (G : Graph n) (r : Rim G k) (E : Exterior G r)
    (odd : k%2=1) (large : 5≤k) (small : k≤9) (shorter : MissingShorterOdd G k)
    {u v : Fin (n-k)} (left : E.contact u=2) (right : E.contact v=2)
    (paths : ∀ l,4≤l → l≤8 → l%2=0 → Nonempty ((relation E.graph).SimplePath l u v)) :
    G.ContainsCycle 13 := by
  obtain ⟨a,ha,putA⟩  := (oldDoubleContact% Erdos556External.C13OddRimDoubleContacts.pair) E odd large shorter u left
  obtain ⟨b,hb,putB⟩  := (oldDoubleContact% Erdos556External.C13OddRimDoubleContacts.pair) E odd large shorter v right
  obtain ⟨x,y,g,gap,parity,link⟩  := (oldDoubleContact% Erdos556External.C13OddRimDoubleContacts.arc) (⟨k,by omega⟩ : Fin 12) large odd a b ha hb
  have bound := g.isLt
  have length (d : Nat) (h₁ : d≤11) : d+1+(11-d)+1=13 := by omega
  obtain ⟨P⟩ := paths (11-g.val) (by change g.val<k at bound;omega) (by omega) (by omega)
  rcases link with direction|direction
  · have joined := C13ExteriorRimSplice.along_exterior G r E g.isLt ((oldDoubleContact% Erdos556External.C13OddRimDoubleContacts.anchor) a ha x)
      P.reverse (direction.symm ▸ putB y) (putA x)
    rwa [length g.val (by change g.val<k at bound;omega)] at joined
  have joined := C13ExteriorRimSplice.along_exterior G r E g.isLt ((oldDoubleContact% Erdos556External.C13OddRimDoubleContacts.anchor) b hb y)
    P (direction.symm ▸ putA x) (putB y)
  rwa [length g.val (by change g.val<k at bound;omega)] at joined

private theorem charge {n k m : Nat} (G : Graph n) (r : Rim G k) (E : Exterior G r)
    (f : Fin m ↪ Fin (n-k)) (odd : k%2=1) (large : 5≤k) (small : k≤9)
    (shorter : MissingShorterOdd G k) (avoid : ¬G.ContainsCycle 13) (W : Finset (Fin m))
    (paths : Routes (relation (E.graph.induced f f.injective)) W) :
    (∑ x∈W,E.contact (f x))≤W.card+1 := by
  classical
  let double := W.filter (fun x=>E.contact (f x)=2)
  have one : double.card≤1 := by
    by_contra! two
    obtain ⟨x,hx,y,hy,apart⟩ := Finset.one_lt_card.mp two
    have route (l : Nat) (lo : 4≤l) (hi : l≤8) (parity : l%2=0) :
        Nonempty ((relation E.graph).SimplePath l (f x) (f y)) := by
      obtain ⟨P⟩ := paths x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 apart l lo hi parity
      exact ⟨RamseyC9.Graph.SimplePath.liftInduced f f.injective P⟩
    exact avoid (closes G r E odd large small shorter (Finset.mem_filter.mp hx).2
      (Finset.mem_filter.mp hy).2 route)
  have each (x : Fin m) (hx : x∈W) : E.contact (f x)≤1+(if x∈double then 1 else 0) := by
    by_cases eq : E.contact (f x)=2
    · simp [double,hx,eq]
    have bound := E.cap odd large shorter (f x)
    simp only [double,Finset.mem_filter,hx,true_and,ite_eq_right eq,Nat.add_zero]
    omega
  have total := Finset.sum_le_sum (s:=W) each
  have exact : W.filter (fun x=>x∈double)=double := by ext x;simp [double]
  rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one,←Finset.sum_filter,
    Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one,exact] at total
  omega

#print axioms closes
private theorem doubled (lengths : List Nat) :
    (lengths.map (fun k=>2*k)).sum=2*lengths.sum := by
  induction lengths with
  | nil => simp
  | cons k rest ih => simp [ih,Nat.mul_add]

private theorem cut_charge {n k m : Nat} {G : Graph n} {r : Rim G k} (E : Exterior G r)
    (label : Fin m ↪ Fin (n-k)) (U V : Finset (Fin m)) (apart : Disjoint U V)
    (odd : k%2=1) (large : 5≤k) (small : k≤9) (shorter : MissingShorterOdd G k)
    (avoid : ¬G.ContainsCycle 13)
    (uRoutes : Routes (relation (E.graph.induced label label.injective)) U)
    (vRoutes : Routes (relation (E.graph.induced label label.injective)) V) :
    (∑ i,E.contact i) ≤ 2*(n-k-m)+reducedCut m U.card V.card := by
  classical
  have pay (W : Finset (Fin m)) (paths : Routes
      (relation (E.graph.induced label label.injective)) W) :
      (∑ x∈W,E.contact (label x))≤2*W.card-(W.card-1) := by
    by_cases zero : W.card=0
    · rw [Finset.card_eq_zero.mp zero];simp
    have h := charge G r E label odd large small shorter avoid W paths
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
    (avoid : ¬G.ContainsCycle 13) (small : ∀ k∈lengths,k≤9)
    (uRoutes : Routes (relation (G.induced label label.injective)) U)
    (vRoutes : Routes (relation (G.induced label label.injective)) V) :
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

macro "improvedContactCount%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PentagonTerminalContacts
    `Erdos556External.C13PentagonTerminalContacts.count_on))

theorem pentagon {n m : Nat} (G : Graph n) (r : Rim G 5) (L : Fin m ↪ Fin n)
    (shorter : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (clean : Disjoint (Set.range r.vertices) (Set.range L))
    (U V : Finset (Fin m)) (apart : Disjoint U V)
    (left : Routes (relation (G.induced L L.injective)) U)
    (right : Routes (relation (G.induced L L.injective)) V) :
    directed G (image r.vertices) (image L) ≤ reducedCut m U.card V.card := by
  classical
  obtain ⟨E,f,same⟩ := C13PentagonTerminalView.realize G r L shorter clean
  have left' : Routes (relation (E.graph.induced f f.injective)) U := by
    change Routes (relation (G.induced (f.trans E.label) (f.trans E.label).injective)) U
    rwa [same]
  have right' : Routes (relation (E.graph.induced f f.injective)) V := by
    change Routes (relation (G.induced (f.trans E.label) (f.trans E.label).injective)) V
    rwa [same]
  rw [show image L=Finset.univ.map L from rfl,improvedContactCount%]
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
  have uBound := charge G r E f (by decide) (by decide) (by decide) shorter avoid U left'
  have vBound := charge G r E f (by decide) (by decide) (by decide) shorter avoid V right'
  have uCap : (∑ x∈U,E.contact (f x))≤2*U.card-(U.card-1) := by
    by_cases zero : U.card=0
    · simp [Finset.card_eq_zero.mp zero]
    omega
  have vCap : (∑ x∈V,E.contact (f x))≤2*V.card-(V.card-1) := by
    by_cases zero : V.card=0
    · simp [Finset.card_eq_zero.mp zero]
    omega
  rw [←complete,Finset.sum_union split,Finset.sum_union apart]
  unfold reducedCut
  omega

theorem same_shores {n m p : Nat} (G : Graph n) (L : Fin m ↪ Fin n) (tail : List Nat)
    (chain : Chain G m L (List.replicate p 5++tail)) (small : ∀ k∈tail,k≤9)
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (U V : Finset (Fin m)) (apart : Disjoint U V)
    (uRoutes : Routes (relation (G.induced L L.injective)) U)
    (vRoutes : Routes (relation (G.induced L L.injective)) V) :
    G.edgeCount≤(G.induced L L.injective).edgeCount+C13Order49MixedLedger.packing p tail+
      (p+tail.length)*C13WideSuffixBudget.reducedCut m U.card V.card := by
  let rate := C13WideSuffixBudget.reducedCut m U.card V.card
  have h := C13Order49MixedLedger.account G L tail chain short avoid rate rate
    (fun r clean=>pentagon G r L short avoid clean U V apart uRoutes vRoutes) (by
    intro u A B same actual
    let F := G.induced A A.injective
    have avoids : ¬F.ContainsCycle 13 := by
      rintro ⟨f,inj,edges⟩
      exact avoid ⟨A ∘ f,A.injective.comp inj,edges⟩
    have pull (S : Finset (Fin m)) (paths : Routes (relation (G.induced L L.injective)) S) :
        Routes (relation (F.induced B B.injective)) S := by
      change Routes (relation (G.induced (B.trans A) (B.trans A).injective)) S
      rwa [same]
    have cap := account actual U V apart avoids small (pull U uRoutes) (pull V vRoutes)
    change F.edgeCount≤(G.induced (B.trans A) (B.trans A).injective).edgeCount+
      tail.sum+crossCycles tail+tail.length*rate at cap
    rwa [same] at cap)
  change _≤_+(p+tail.length)*rate
  rw [Nat.add_mul]
  omega

#print axioms same_shores
end Erdos556External.C13Order49ImprovedAttachments
