module
import all Erdos556External.BipartiteNoBackwardEnd

/-! Christian Hissibini. Keep the same least attainable index under
a same-support change of its traversal. The route's first departure
is reused at its real vertex. -/
namespace Erdos556External.BipartiteLeastReorientation

open SimpleGraph BipartiteMaximumPathPacking BipartitePackingResidue
open BipartitePackingCounts BipartiteForwardPacking BipartitePackingEnds
open BipartiteLeastReturn BipartitePackedCycle
set_option autoImplicit false
universe u

theorem first_member {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) : first P∈P.support :=
  List.mem_ofFn.2 ⟨⟨0,by have := P.positive;omega⟩,rfl⟩

private theorem start_covered {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    {target start : V} {paths : List (PairedPath G side)}
    (route : Forward target paths start) : start∈supports paths := by
  induction route with
  | skip p h ih => exact List.mem_append_right _ ih
  | stop p ps i j order edge =>
    exact List.mem_append_left _ (slot_in_support p false i)
  | jump p i j order edge later ih =>
    exact List.mem_append_left _ (slot_in_support p false i)

private theorem departure {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    {target start : V} (P : PairedPath G side) (tail : List (PairedPath G side))
    (apart : (P.support++supports tail).Nodup) (startIn : start∈P.support)
    (route : Forward target (P::tail) start) :
    ∃ j : Fin P.pairs,G.Adj (ySlot P j) target ∨
      ∃ v,G.Adj (ySlot P j) v ∧ Forward target tail v := by
  cases route with
  | skip p other =>
    exact False.elim ((List.nodup_append.1 apart).2.2 _ startIn _
      (start_covered other) rfl)
  | stop p ps i j order edge => exact ⟨j,Or.inl edge⟩
  | jump p i j order edge later => exact ⟨j,Or.inr ⟨_,edge,later⟩⟩

/-- A later replacement leaves the first packed path intact. It
is enough to keep the old true-side exterior vertex uncovered. -/
theorem keep_front {V : Type u} [Fintype V] {G : SimpleGraph V} {side : V → Bool}
    (proper : ∀ x y,G.Adj x y → side x≠side y) (L : Least G side)
    (next : Best G side) (Q : PairedPath G side)
    (shape : next.current.paths=L.result.before++Q::L.result.later)
    (keep : ∀ v,side v=true → v∉supports L.best.current.paths → v∉supports next.current.paths) :
    FrontContact next false := by
  obtain ⟨A,tail,head,y,fresh,outbound⟩ := L.front
  have label : side y=true := adjacent_part proper (first_part A) outbound
  have remains : y∉supports next.current.paths := keep y label fresh
  have notEmpty : L.result.before≠[] := by
    intro none
    have count := L.result.atIndex
    rw [none] at count
    have := positive proper L
    simp_all
  cases before : L.result.before with
  | nil => exact False.elim (notEmpty before)
  | cons P rest =>
    have was : L.best.current.paths=P::(rest++L.result.here::L.result.later) := by
      simpa only [before,List.cons_append] using L.result.place
    have now : next.current.paths=P::(rest++Q::L.result.later) := by
      simpa only [before,List.cons_append] using shape
    have equal : A=P := (List.cons.inj (head.symm.trans was)).1
    exact ⟨P,_,now,y,remains,equal ▸ outbound⟩

theorem reorient {V : Type u} [Fintype V] {G : SimpleGraph V} {side : V → Bool}
    (proper : ∀ x y,G.Adj x y → side x≠side y) (L : Least G side)
    (Q : PairedPath G side) (same : Q.pairs=L.result.here.pairs)
    (covers : Q.support.Perm L.result.here.support) :
    ∃ M : Least G side,M.result.here=Q ∧ M.result.before=L.result.before ∧
      M.result.later=L.result.later ∧
      (supports M.best.current.paths).Perm (supports L.best.current.paths) := by
  obtain ⟨next,newPlace,_,sameSupport⟩ :=
    keep_best L.best L.result.before L.result.later L.result.here Q L.result.place same covers
  have front := keep_front proper L next Q newPlace (fun v _ fresh hit => fresh (sameSupport.mem_iff.1 hit))
  have known := L.best.current.disjoint
  rw [L.result.place] at known
  have apart : (L.result.here.support++supports L.result.later).Nodup := by
    simp only [supports,List.flatMap_append,List.flatMap_cons] at known
    exact (List.nodup_append.1 known).2.1
  obtain ⟨j,exits⟩ := departure L.result.here L.result.later apart
    (first_member L.result.here) L.result.path
  have original : ySlot L.result.here j∈L.result.here.support := slot_in_support _ true j
  have remains := covers.mem_iff.2 original
  have label : side (ySlot L.result.here j)=true := slot_part _ true j
  obtain ⟨k,atK⟩ := slot_of_member Q true remains label
  change ySlot Q k=ySlot L.result.here j at atK
  let identity : Fin Q.pairs := ⟨0,Q.positive⟩
  have path : Forward L.result.vertex (Q::L.result.later) (first Q) := by
    rcases exits with direct|⟨v,hop,suffix⟩
    · exact Forward.stop Q L.result.later identity k (Nat.zero_le _) (atK.symm ▸ direct)
    · exact Forward.jump Q identity k (Nat.zero_le _) (atK.symm ▸ hop) suffix
  have fresh := (leftover_iff L.best.current false L.result.vertex).1 L.result.residual
  have residual : L.result.vertex∈leftover next.current false :=
    (leftover_iff next.current false L.result.vertex).2
      ⟨fresh.1,fun hit => fresh.2 (sameSupport.mem_iff.1 hit)⟩
  let returning : Returning next L.index :=
    ⟨L.result.before,Q,L.result.later,newPlace,L.result.atIndex,L.result.vertex,residual,path⟩
  let updated : Least G side := ⟨next,front,L.index,returning,L.least⟩
  exact ⟨updated,rfl,rfl,rfl,sameSupport⟩

#check keep_front
#print axioms keep_front
#check reorient
#print axioms reorient

end Erdos556External.BipartiteLeastReorientation
