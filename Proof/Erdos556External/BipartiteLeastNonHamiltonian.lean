module
import all Erdos556External.BipartiteLeastReorientation
import all Erdos556External.BipartitePackingFreshSplice

/-! Christian Hissibini. A closed traversal at the least return
would isolate its real block and its residual first-side neighbours. -/
namespace Erdos556External.BipartiteLeastNonHamiltonian

open SimpleGraph BipartiteMaximumPathPacking BipartitePackingResidue
open BipartitePackingCounts BipartiteForwardPacking BipartitePackingEnds BipartitePackedHamiltonian
open BipartiteLeastReturn BipartiteNoBackwardEnd BipartiteLeastReorientation BipartitePackingFreshSplice
set_option autoImplicit false
universe u

private theorem uncovered_of_partition {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (best : Best G side) (pre tail : List (PairedPath G side)) (P : PairedPath G side)
    (place : best.current.paths=pre++P::tail) {x : V}
    (outside : x∉P.support) (early : x∉supports pre) (late : x∉supports tail) :
    x∉supports best.current.paths := by
  rw [place]
  simp only [supports,List.flatMap_append,List.flatMap_cons,List.mem_append,not_or]
  exact ⟨early,outside,late⟩

/-- Step (3) of GRS at the globally least attainable return. -/
theorem nonhamiltonian {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {side : V → Bool} (proper : ∀ x y,G.Adj x y → side x≠side y)
    (connected : G.Connected) {c : Nat}
    (high : ∀ x y,side x=false → side y=true → c<G.degree x+G.degree y)
    (short : ∀ P : PairedPath G side,P.pairs≤c) (L : Least G side) :
    ¬Hamiltonian L.result.here := by
  classical
  intro closed
  let P := L.result.here
  let U : Set V := {v | v∈P.support ∨
    (v∈leftover L.best.current false ∧ ∃ w∈P.support,G.Adj w v)}
  have beforeSome : L.result.before≠[] := by
    intro none
    have count := L.result.atIndex
    rw [none] at count
    have pos := positive proper L
    simp_all
  obtain ⟨R,occurs⟩ := List.exists_mem_of_ne_nil L.result.before beforeSome
  have prior : first R∈supports L.result.before := List.mem_flatMap.2 ⟨R,occurs,first_member R⟩
  have regular : (supports L.result.before++(P.support++supports L.result.later)).Nodup := by
    simpa only [L.result.place,supports,List.flatMap_append,List.flatMap_cons,P] using L.best.current.disjoint
  have notHere : first R∉P.support := by
    intro h
    exact (List.nodup_append.1 regular).2.2 _ prior _ (List.mem_append_left _ h) rfl
  have notOutside : first R∉leftover L.best.current false := by
    intro h
    apply ((leftover_iff L.best.current false (first R)).1 h).2
    rw [L.result.place]
    simp only [supports,List.flatMap_append,List.flatMap_cons]
    exact List.mem_append_left _ prior
  have absent : first R∉U := by
    rintro (here|h)
    · exact notHere here
    · exact notOutside h.1
  have new_excludes (a b : V) (here : a∈P.support) (absent : b∉P.support) (edge : G.Adj a b) :
      b∈leftover L.best.current false := by
    obtain ⟨Q,width,cover,atQ⟩ := traverse_at P closed here
    obtain ⟨M,mid,pre,late,support⟩ := reorient proper L Q width cover
    have bNot : b∉M.result.here.support := by
      intro member
      rw [mid] at member
      exact absent (cover.mem_iff.1 member)
    have aTrue : side a=true := by
      cases h : side a
      · have start : first M.result.here=a := by simpa [h,mid] using atQ
        exact False.elim (bNot (first_within proper M (start.symm ▸ edge)))
      · rfl
    have atLast : last M.result.here=a := by simpa [aTrue,mid] using atQ
    have fromLast : G.Adj (last M.result.here) b := atLast.symm ▸ edge
    have noEarlier : b∉supports M.result.before := fun h =>
      last_avoids_earlier proper high short M h fromLast
    have noLater : b∉supports M.result.later := fun h =>
      (not_later proper M.best M.result.before M.result.later M.result.here M.result.place h).2 fromLast
    have fresh := uncovered_of_partition M.best M.result.before M.result.later M.result.here
      M.result.place bNot noEarlier noLater
    exact (leftover_iff L.best.current false b).2
      ⟨adjacent_part proper aTrue edge,fun h => fresh (support.mem_iff.2 h)⟩
  have old_neighbours (a b : V) (outside : a∈leftover L.best.current false)
      (w : V) (within : w∈P.support) (join : G.Adj w a) (edge : G.Adj a b) : b∈P.support := by
    by_contra off
    have fresh := (leftover_iff L.best.current false a).1 outside
    have bSide : side b=true := adjacent_part proper fresh.1 edge
    by_cases early : b∈supports L.result.before
    · obtain ⟨Q,inQ,there⟩ := List.mem_flatMap.1 early
      obtain ⟨j,rfl⟩ := slot_of_member Q true there bSide
      exact earlier_avoids_residue L inQ j outside edge.symm
    by_cases late : b∈supports L.result.later
    · have wSide : side w=true := adjacent_part proper fresh.1 join.symm
      obtain ⟨Q,width,cover,ends⟩ := traverse_at P closed within
      have lastQ : last Q=w := by simpa [wSide] using ends
      obtain ⟨M,mid,pre,tail,keeps⟩ := reorient proper L Q width cover
      rw [←tail] at late
      obtain ⟨T,onT,there⟩ := List.mem_flatMap.1 late
      obtain ⟨middle,after,located⟩ := List.append_of_mem onT
      have newShape : M.best.current.paths=M.result.before++M.result.here::middle++T::after := by
        simpa only [located,List.append_assoc,List.cons_append] using M.result.place
      have contact : G.Adj (last M.result.here) a := by rw [mid,lastQ];exact join
      obtain ⟨j,rfl⟩ := slot_of_member T true there bSide
      exact no_residual_contact_later M.best M.result.before middle after M.result.here T newShape
        a fresh.1 (fun h => fresh.2 (keeps.mem_iff.1 h)) contact j edge
    have bFresh : b∉supports L.best.current.paths :=
      uncovered_of_partition L.best L.result.before L.result.later L.result.here L.result.place off early late
    exact residue_independent proper L.best fresh.2 bFresh edge
  have stable {a b : V} (present : a∈U) (edge : G.Adj a b) : b∈U := by
    by_cases inside : b∈P.support
    · exact Or.inl inside
    rcases present with here|⟨residual,w,insideW,enters⟩
    · exact Or.inr ⟨new_excludes a b here inside edge,a,here,edge⟩
    exact False.elim (inside (old_neighbours a b residual w insideW enters edge))
  exact absent (BipartitePackingEnds.closed_side
    connected U (Or.inl (first_member P)) stable (first R))

theorem at_least_two_pairs {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) (openOnly : ¬Hamiltonian P) : 2≤P.pairs := by
  by_contra! small
  have one : P.pairs=1 := by have := P.positive;omega
  have step := P.path.step ⟨0,by omega⟩
  have close : BipartitePackedCycle.Closed P := by
    have final : 2*P.pairs-1=1 := by omega
    change G.Adj (last P) (first P)
    simpa only [final,first,last,Nat.zero_add] using step.symm
  exact openOnly ⟨P,rfl,List.Perm.refl _,close⟩

#check nonhamiltonian
#print axioms nonhamiltonian

end Erdos556External.BipartiteLeastNonHamiltonian
