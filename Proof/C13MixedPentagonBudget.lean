module
public meta import Lean.PrivateName
import all C13ChainPrefix

/-! Christian Hissibini, private. Charge the actual cuts in a chain
of pentagons followed by one longer shortest odd rim. -/
namespace Erdos556External.C13MixedPentagonBudget

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C13TerminalChain C13TerminalSafe C13TerminalCharges
open C12ShortCircumference (relation)
open C13PartitionEdgeLedger (directed)
open C13PentagonPartitionBudget (image)
open C13Order44PureNumbers (pack)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "mixedContactRow%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PentagonCutMatching name.getId))

private theorem row_sum {n : Nat} (G : Graph n) (r : Rim G 5) (S : Finset (Fin n)) :
    directed G (image r.vertices) S=∑ x∈S,(touches r x).card := by
  classical
  unfold directed
  simp only [Finset.sum_map]
  rw [Finset.sum_comm (f:=fun i x=>if G.adj (r.vertices i) x then (1 : Nat) else 0)]
  exact Finset.sum_congr rfl (fun x _=>
    ((mixedContactRow% Erdos556External.C13PentagonCutMatching.as_sum) r x).symm)

private theorem extend_cut {n m u : Nat} (G : Graph n) (r : Rim G 5)
    (A : Fin u ↪ Fin n) (L : Fin m ↪ Fin n) (B : Fin m ↪ Fin u)
    (same : B.trans A=L) (outsideA : Disjoint (Set.range r.vertices) (Set.range A))
    (shorter : MissingShorterOdd G 5) (charge : Nat)
    (far : directed G (image r.vertices) (image L)≤charge) :
    directed G (image r.vertices) (image A)≤charge+2*(u-m) := by
  classical
  have included : image L⊆image A := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_map.mpr ⟨B i,Finset.mem_univ _,DFunLike.congr_fun same i⟩
  let buffer := image A \ image L
  have bufferCard : buffer.card=u-m := by
    change (image A \ image L).card=u-m
    rw [Finset.card_sdiff_of_subset included]
    simp [image]
  have apart : Disjoint (image L) buffer := Finset.disjoint_left.mpr
    (fun _ hx hy=>(Finset.mem_sdiff.mp hy).2 hx)
  have eq : image L∪buffer=image A := Finset.union_sdiff_of_subset included
  have near := Finset.sum_le_sum (s:=buffer) (f:=fun x=>(touches r x).card) (g:=fun _=>(2 : Nat)) (fun x hx=>by
    have inA := (Finset.mem_sdiff.mp hx).1
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp inA
    exact at_most_two_contacts G r (by decide) (by decide) shorter _ (fun j collision=>
      Set.disjoint_left.mp outsideA ⟨j,collision⟩ ⟨i,rfl⟩))
  rw [Finset.sum_const,Nat.nsmul_eq_mul,bufferCard] at near
  rw [row_sum] at far
  rw [row_sum,←eq,Finset.sum_union apart]
  omega

def mixedPack (p g : Nat) : Nat := pack p+g+p*(2*g)

theorem account {n m p g : Nat} (G : Graph n) (L : Fin m ↪ Fin n)
    (chain : Chain G m L (List.replicate p 5++[g])) (positive : 1≤p) (small : g≤11)
    (shorter : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (U V : Finset (Fin m)) (apart : Disjoint U V)
    (uRoutes : Routes (relation (G.induced L L.injective)) U (List.replicate p 5++[g]))
    (vRoutes : Routes (relation (G.induced L L.injective)) V (List.replicate p 5++[g])) :
    G.edgeCount≤(G.induced L L.injective).edgeCount+mixedPack p g+(p+1)*shoreCharge m U.card V.card := by
  classical
  obtain ⟨u,A,B,front,back,same⟩ := C13ChainPrefix.split chain _ _ rfl
  let F := G.induced A A.injective
  have avoids : ¬F.ContainsCycle 13 := by
    rintro ⟨f,inj,edges⟩
    exact avoid ⟨A ∘ f,A.injective.comp inj,edges⟩
  have bEdges : (F.induced B B.injective).edgeCount=(G.induced L L.injective).edgeCount := by
    change (G.induced (B.trans A) (B.trans A).injective).edgeCount=_
    rw [same]
  have five : 5∈List.replicate p 5++[g] := List.mem_append.mpr (.inl
    (List.mem_replicate.mpr ⟨by omega,rfl⟩))
  have last : g∈List.replicate p 5++[g] := List.mem_append.mpr (.inr List.mem_cons_self)
  have restrict (S : Finset (Fin m)) (paths : Routes (relation (G.induced L L.injective)) S (List.replicate p 5++[g])) :
      Routes (relation (F.induced B B.injective)) S [g] := by
    change Routes (relation (G.induced (B.trans A) (B.trans A).injective)) S [g]
    rw [same]
    intro j hj
    rw [List.mem_singleton.mp hj]
    exact paths g last
  have u5 : Routes (relation (G.induced L L.injective)) U [5] := by
    intro j hj
    rw [List.mem_singleton.mp hj]
    exact uRoutes 5 five
  have v5 : Routes (relation (G.induced L L.injective)) V [5] := by
    intro j hj
    rw [List.mem_singleton.mp hj]
    exact vRoutes 5 five
  let bound := shoreCharge m U.card V.card
  have mass := C13TerminalCharges.Chain.size back
  have delta : u-m=g := by simp at mass;omega
  have remaining := C13TerminalCharges.account back U V apart avoids (by simpa using small)
    (restrict U uRoutes) (restrict V vRoutes)
  change F.edgeCount≤(F.induced B B.injective).edgeCount+[g].sum+
    C13TerminalCutNumbers.crossCycles [g]+[g].length*bound at remaining
  rw [bEdges] at remaining
  simp only [List.sum_cons,List.sum_nil,Nat.add_zero,C13TerminalCutNumbers.crossCycles,
    List.map_nil,List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul] at remaining
  have leading := C13PurePentagonBudget.account G A front shorter avoid (bound+2*g) (fun r apartA=>by
    have apartL : Disjoint (Set.range r.vertices) (Set.range L) := Set.disjoint_left.mpr (by
      intro x hx hl
      obtain ⟨i,rfl⟩ := hl
      exact Set.disjoint_left.mp apartA hx ⟨B i,DFunLike.congr_fun same i⟩)
    have term := C13PentagonTerminalContacts.marked G r L shorter avoid apartL U V apart u5 v5
    have larger := extend_cut G r A L B same apartA shorter bound term
    rwa [delta] at larger)
  change G.edgeCount≤F.edgeCount+pack p+p*(bound+2*g) at leading
  change G.edgeCount≤(G.induced L L.injective).edgeCount+mixedPack p g+(p+1)*bound
  rw [Nat.mul_add] at leading
  rw [Nat.add_mul,Nat.one_mul]
  unfold mixedPack
  omega

#print axioms account
end Erdos556External.C13MixedPentagonBudget
