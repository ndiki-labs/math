module
import all Erdos556External.BipartiteLeastExchange
import all Erdos556External.BipartitePackingFlip

/-! Christian Hissibini. The restricted balanced GRS conclusion
used at threshold 116. The one-vertex exchange may spend one unit,
which is available in the actual range a ≤ 2c. -/
namespace Erdos556External.BipartiteBalancedGRSFinal

open SimpleGraph BipartiteMaximumPathPacking BipartitePackingResidue BipartitePackingCounts
open BipartitePackedHamiltonian BipartitePackingEnds BipartiteLeastReturn BipartiteLeastReorientation
open BipartiteNoBackwardEnd BipartiteLeastNonHamiltonian BipartiteLeastExchange BipartitePackingFlip
open BipartiteGRSReduction (population BalancedStep)
open scoped Classical
set_option autoImplicit false
universe u

private theorem last_split {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {side : V → Bool}
    (proper : ∀ x y,G.Adj x y → side x≠side y) {c : Nat}
    (high : ∀ x y,side x=false → side y=true → c<G.degree x+G.degree y)
    (short : ∀ P : PairedPath G side,P.pairs≤c) (L : Least G side)
    {v : V} (edge : G.Adj (last L.result.here) v) :
    v∈verticesOf L.result.here false ∨ v∈leftover L.best.current false := by
  have part : side v=false := adjacent_part proper (last_part L.result.here) edge
  by_cases here : v∈L.result.here.support
  · exact Or.inl ((verticesOf_iff _ false v).2 ⟨here,part⟩)
  have before : v∉supports L.result.before := fun earlier =>
    last_avoids_earlier proper high short L earlier edge
  have after : v∉supports L.result.later := fun later =>
    (not_later proper L.best L.result.before L.result.later L.result.here L.result.place later).2 edge
  have fresh : v∉supports L.best.current.paths := by
    rw [L.result.place]
    simp only [supports,List.flatMap_append,List.flatMap_cons,List.mem_append,not_or]
    exact ⟨before,here,after⟩
  exact Or.inr ((leftover_iff L.best.current false v).2 ⟨part,fresh⟩)

private theorem row_partition {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} (inside outside : Finset V)
    (apart : Disjoint inside outside) (covers : G.neighborFinset v⊆inside∪outside) :
    G.degree v=(G.neighborFinset v∩inside).card+(G.neighborFinset v∩outside).card := by
  classical
  have split : G.neighborFinset v=(G.neighborFinset v∩inside)∪(G.neighborFinset v∩outside) := by
    ext w
    constructor
    · intro hit
      rcases Finset.mem_union.1 (covers hit) with one|two
      · exact Finset.mem_union.2 (Or.inl (Finset.mem_inter.2 ⟨hit,one⟩))
      exact Finset.mem_union.2 (Or.inr (Finset.mem_inter.2 ⟨hit,two⟩))
    · intro hit
      exact (Finset.mem_union.1 hit).elim (fun h => (Finset.mem_inter.1 h).1)
        (fun h => (Finset.mem_inter.1 h).1)
  have separate : Disjoint (G.neighborFinset v∩inside) (G.neighborFinset v∩outside) :=
    apart.mono Finset.inter_subset_right Finset.inter_subset_right
  have result := congrArg Finset.card split
  rw [card_neighborFinset_eq_degree,Finset.card_union_of_disjoint separate] at result
  exact result

private theorem internal_budget {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {side : V → Bool}
    (proper : ∀ x y,G.Adj x y → side x≠side y) (connected : G.Connected) {c : Nat}
    (high : ∀ x y,side x=false → side y=true → c<G.degree x+G.degree y)
    (short : ∀ P : PairedPath G side,P.pairs≤c) (L : Least G side) :
    G.degree (first L.result.here)+
      (G.neighborFinset (last L.result.here)∩verticesOf L.result.here false).card≤L.result.here.pairs := by
  have a := degree_inside proper L.result.here (b := true) (first_part L.result.here)
    (fun _ e => first_within proper L e)
  have b := contact_count L.result.here (last L.result.here) false
  by_contra! tooMany
  apply nonhamiltonian proper connected high short L
  exact too_many_inner_contacts L.result.here (by rw [a,b];exact tooMany)

private theorem previous_mass {V : Type u} [Fintype V] {G : SimpleGraph V} {side : V → Bool}
    (proper : ∀ x y,G.Adj x y → side x≠side y) (L : Least G side) :
    2*L.result.here.pairs+(leftover L.best.current false).card≤population side false := by
  have counts := counts L.best.current false
  have nonempty : L.result.before≠[] := by
    intro none
    have length := L.result.atIndex
    rw [none] at length
    have pos := positive proper L
    simp_all
  cases earlier : L.result.before with
  | nil => exact False.elim (nonempty earlier)
  | cons Q qs =>
    have position : L.best.current.paths=[]++Q::qs++L.result.here::L.result.later := by
      simpa only [earlier,List.cons_append,List.nil_append] using L.result.place
    have width := ordered L.best [] qs L.result.later Q L.result.here position
    have exactOrder : L.best.current.total=Q.pairs+
        (qs.map PairedPath.pairs).sum+L.result.here.pairs+(L.result.later.map PairedPath.pairs).sum := by
      simp [Packing.total,Packing.sizes,L.result.place,earlier,List.sum_append,Nat.add_assoc]
    omega

private theorem degree_contradiction {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {side : V → Bool}
    (proper : ∀ x y,G.Adj x y → side x≠side y) (connected : G.Connected) {c : Nat}
    (cap : population side false≤2*c)
    (high : ∀ x y,side x=false → side y=true → c<G.degree x+G.degree y)
    (short : ∀ P : PairedPath G side,P.pairs≤c) (L : Least G side) : False := by
  classical
  let P := L.result.here
  let a := first P
  let y := last P
  let z := initialTrue P
  let X := verticesOf P false
  let R := leftover L.best.current false
  have Xused : ∀ v∈X,v∈supports L.best.current.paths := by
    intro v inside
    have chosen := (verticesOf_iff P false v).1 inside
    exact List.mem_flatMap.2 ⟨P,by simp [P,L.result.place],chosen.1⟩
  have separate : Disjoint X R := by
    apply Finset.disjoint_left.2
    intro v inX inR
    exact ((leftover_iff L.best.current false v).1 inR).2 (Xused v inX)
  have here : a∈X := (verticesOf_iff P false a).2 ⟨first_member P,first_part P⟩
  have own : G.neighborFinset y⊆X∪R := by
    intro v h
    exact Finset.mem_union.2 (last_split proper high short L ((G.mem_neighborFinset y v).1 h))
  have yDegree := row_partition X R separate own
  have primary := internal_budget proper connected high short L
  change G.degree a+(G.neighborFinset y∩X).card≤P.pairs at primary
  have starting := high a y (first_part P) (last_part P)
  have supplies := short P
  obtain ⟨x,onX⟩ := Finset.card_pos.1 (by omega : 0<(G.neighborFinset y∩R).card)
  obtain ⟨contact,xResidue⟩ := Finset.mem_inter.1 onX
  have xEdge : G.Adj x y := ((G.mem_neighborFinset y x).1 contact).symm
  obtain ⟨E⟩ := exchange proper L x xResidue xEdge
  let M := E.next
  let X' := verticesOf M.result.here false
  have secondary := internal_budget proper connected high short M
  rw [E.starts,E.ends,E.pairs] at secondary
  change G.degree x+(G.neighborFinset z∩X').card≤P.pairs at secondary
  have outerSeparate :
      Disjoint (G.neighborFinset y∩R) (G.neighborFinset z∩R) := by
    apply Finset.disjoint_left.2
    intro v hitsY hitsZ
    have vertex := (Finset.mem_inter.1 hitsY).2
    have touchY := (G.mem_neighborFinset y v).1 (Finset.mem_inter.1 hitsY).1
    have touchZ := (G.mem_neighborFinset z v).1 (Finset.mem_inter.1 hitsZ).1
    obtain ⟨N⟩ := exchange proper L v vertex touchY.symm
    have closes : BipartitePackedCycle.Closed N.next.result.here := by
      change G.Adj (last N.next.result.here) (first N.next.result.here)
      rw [N.starts,N.ends]
      exact touchZ
    exact nonhamiltonian proper connected high short N.next
      ⟨N.next.result.here,rfl,List.Perm.refl _,closes⟩
  have outCount : (G.neighborFinset y∩R).card+(G.neighborFinset z∩R).card≤R.card := by
    rw [←Finset.card_union_of_disjoint outerSeparate]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
  have sideZ : side z=true := adjacent_part proper (first_part P) (old_first_edge P)
  have zAllowed : G.neighborFinset z⊆X∪R := by
    intro v neighbour
    have edge := (G.mem_neighborFinset z v).1 neighbour
    have vSide : side v=false := adjacent_part proper sideZ edge
    have endsAt : last M.result.here=z := E.ends
    have newEdge : G.Adj (last M.result.here) v := by
      rw [endsAt]
      exact edge
    have onNew := last_split proper high short M newEdge
    rcases onNew with inside|residue
    · have member := (verticesOf_iff M.result.here false v).1 inside
      rcases List.mem_cons.1 (E.sameBlockTail.mem_iff.1 member.1) with same|tail
      · exact Finset.mem_union.2 (Or.inr (same.symm ▸ xResidue))
      have old : v∈P.support := List.mem_of_mem_drop tail
      exact Finset.mem_union.2 (Or.inl ((verticesOf_iff P false v).2 ⟨old,vSide⟩))
    by_cases packed : v∈supports L.best.current.paths
    · have equal : v=a := by
        by_contra different
        exact ((leftover_iff M.best.current false v).1 residue).2
          ((E.track v).2 (Or.inr ⟨packed,different⟩))
      exact Finset.mem_union.2 (Or.inl (equal.symm ▸ here))
    exact Finset.mem_union.2 (Or.inr ((leftover_iff L.best.current false v).2 ⟨vSide,packed⟩))
  have zDegree := row_partition X R separate zAllowed
  have innerLoss : (G.neighborFinset z∩X).card≤(G.neighborFinset z∩X').card+1 := by
    have contain : G.neighborFinset z∩X⊆insert a (G.neighborFinset z∩X') := by
      intro v actual
      by_cases same : v=a
      · exact Finset.mem_insert.2 (Or.inl same)
      obtain ⟨neighbour,old⟩ := Finset.mem_inter.1 actual
      obtain ⟨onP,mark⟩ := (verticesOf_iff P false v).1 old
      rw [split_first_support P] at onP
      have tail := (List.mem_cons.1 onP).resolve_left same
      have present : v∈M.result.here.support := E.sameBlockTail.mem_iff.2 (List.mem_cons_of_mem x tail)
      exact Finset.mem_insert.2
        (Or.inr (Finset.mem_inter.2 ⟨neighbour,(verticesOf_iff M.result.here false v).2 ⟨present,mark⟩⟩))
    exact (Finset.card_le_card contain).trans (Finset.card_insert_le _ _)
  have another := high x z ((leftover_iff L.best.current false x).1 xResidue).1 sideZ
  have mass := previous_mass proper L
  change 2*P.pairs+R.card≤population side false at mass
  omega

private theorem no_high_pair_sum {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {side : V → Bool}
    (proper : ∀ x y,G.Adj x y → side x≠side y) (connected : G.Connected) {c : Nat}
    (more : c+1<population side false) (cap : population side false≤2*c)
    (balanced : population side false=population side true)
    (short : ∀ P : PairedPath G side,P.pairs≤c)
    (shortSwapped : ∀ P : PairedPath G (swapSide side),P.pairs≤c)
    (high : ∀ x y,side x=false → side y=true → c<G.degree x+G.degree y) : False := by
  classical
  obtain ⟨best⟩ := exists_best G side
  have good : best.current.paths≠[] := by
    intro empty
    have hasA : 0<(sideVertices side false).card := by rw [side_card];omega
    have hasB : 0<(sideVertices side true).card := by rw [side_card,←balanced];omega
    obtain ⟨x,markX⟩ := Finset.card_pos.1 hasA
    obtain ⟨y,markY⟩ := Finset.card_pos.1 hasB
    have X : side x=false := (Finset.mem_filter.1 markX).2
    have Y : side y=true := (Finset.mem_filter.1 markY).2
    have different : x≠y := by
      intro clash
      have same := congrArg side clash
      rw [X,Y] at same
      cases same
    obtain ⟨z,edge⟩ := has_neighbour_of_connected connected different
    exact residue_independent proper best (by simp [empty,supports]) (by simp [empty,supports]) edge
  obtain ⟨P,tail,shape⟩ : ∃ P tail,best.current.paths=P::tail := by
    cases h : best.current.paths with
    | nil => exact False.elim (good h)
    | cons P tail => exact ⟨P,tail,rfl⟩
  obtain ⟨next,b,front⟩ := front_contact proper connected (by omega : c<population side false)
    high short best P tail shape
  cases b
  · obtain ⟨L⟩ := choose proper connected balanced next front
    exact degree_contradiction proper connected cap high short L
  have proper' (x y : V) (edge : G.Adj x y) : swapSide side x≠swapSide side y := by
    intro equality
    have original := congrArg Bool.not equality
    exact proper x y edge (by simpa using original)
  have balance' : population (swapSide side) false=population (swapSide side) true := by
    rw [population_swap,population_swap]
    exact balanced.symm
  have cap' : population (swapSide side) false≤2*c := by
    rw [population_swap]
    change population side true≤2*c
    rw [←balanced]
    exact cap
  have high' (x y : V) (X : swapSide side x=false) (Y : swapSide side y=true) :
      c<G.degree x+G.degree y := by
    have xTrue : side x=true := by cases h : side x <;> simp_all
    have yFalse : side y=false := by cases h : side y <;> simp_all
    simpa only [Nat.add_comm] using high y x yFalse xTrue
  obtain ⟨L⟩ := choose proper' connected balance' (flipBest next) (flipped_front next front)
  exact degree_contradiction proper' connected cap' high' shortSwapped L

/-- The exact balanced deletion premise needed by the GRS induction. -/
theorem balanced_step (c : Nat) : BalancedStep.{u} c := by
  intro V _ _ G _ side proper connected more cap balanced noPath
  classical
  by_contra none
  have high (x y : V) (X : side x=false) (Y : side y=true) : c<G.degree x+G.degree y := by
    by_contra! wouldDelete
    exact none ⟨x,y,X,Y,wouldDelete⟩
  exact no_high_pair_sum proper connected more cap balanced (each_short c noPath) (each_short c noPath) high

#check balanced_step
#print axioms balanced_step

end Erdos556External.BipartiteBalancedGRSFinal
