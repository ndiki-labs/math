module
import all Erdos556External.BipartiteLeastNonHamiltonian

/-! Christian Hissibini. Replace the first vertex of the least
returning block by an actual residual neighbour of its last vertex.
The new witness returns directly to the released first vertex. -/
namespace Erdos556External.BipartiteLeastExchange

open SimpleGraph Erdos556.OddWindows BipartiteMaximumPathPacking BipartitePackingResidue
open BipartitePackingCounts BipartiteForwardPacking BipartitePackingEnds
open BipartiteLeastReturn BipartiteLeastReorientation
set_option autoImplicit false
universe u

abbrev initialTrue {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) : V :=
  P.path.vertex ⟨1,by have := P.positive;omega⟩

theorem old_first_edge {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) : G.Adj (first P) (initialTrue P) :=
  P.path.step ⟨0,by have := P.positive;omega⟩

theorem split_first_support {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) : P.support=first P::P.support.drop 1 := by
  have pos : 0<P.support.length := by
    have := P.positive
    simp [PairedPath.support]
    omega
  have head : P.support[0]=first P := List.getElem_ofFn (f := P.path.vertex) pos
  simpa only [List.drop_zero,head,Nat.zero_add] using List.drop_eq_getElem_cons pos

private def changedVertex {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) (x : V) (i : Fin (2*P.pairs)) : V :=
  if zero : i.val=0 then x else P.path.vertex ⟨2*P.pairs-i.val,by omega⟩

private def reverseAfterNew {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) (x : V) (xSide : side x=false) (fresh : x∉P.support)
    (edge : G.Adj x (last P)) : PairedPath G side where
  pairs := P.pairs
  positive := P.positive
  path :=
    { vertex := changedVertex P x
      injective := by
        intro i j same
        have hi := i.isLt
        have hj := j.isLt
        unfold changedVertex at same
        by_cases i0 : i.val=0
        · by_cases j0 : j.val=0
          · exact Fin.ext (by omega)
          · simp only [dif_pos i0,dif_neg j0] at same
            exact False.elim (fresh (List.mem_ofFn.2 ⟨_,same.symm⟩))
        by_cases j0 : j.val=0
        · simp only [dif_neg i0,dif_pos j0] at same
          exact False.elim (fresh (List.mem_ofFn.2 ⟨_,same⟩))
        simp only [dif_neg i0,dif_neg j0] at same
        have equal := congrArg Fin.val (P.path.injective same)
        change 2*P.pairs-i.val=2*P.pairs-j.val at equal
        exact Fin.ext (by omega)
      step := by
        intro i
        have hi := i.isLt
        by_cases zero : i.val=0
        · simpa [changedVertex,zero,last] using edge
        have actual := (P.path.step ⟨2*P.pairs-(i.val+1),by omega⟩).symm
        have atNext : 2*P.pairs-(i.val+1)+1=2*P.pairs-i.val := by omega
        simpa [changedVertex,zero,atNext] using actual }
  phase := by
    intro i
    by_cases zero : i.val=0
    · simpa [changedVertex,zero] using xSide
    have bound := i.isLt
    have earlier := P.phase ⟨2*P.pairs-i.val,by omega⟩
    have parity : (2*P.pairs-i.val)%2=i.val%2 := by omega
    simpa [changedVertex,zero,parity] using earlier

private theorem same_tail {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) (x : V) (xSide : side x=false) (fresh : x∉P.support)
    (edge : G.Adj x (last P)) :
    (reverseAfterNew P x xSide fresh edge).support.Perm (x::P.support.drop 1) := by
  have equal : (reverseAfterNew P x xSide fresh edge).support=x::(P.support.drop 1).reverse := by
    apply List.ext_getElem
    · have positive := P.positive
      simp only [PairedPath.support,reverseAfterNew,List.length_ofFn,List.length_cons,
        List.length_reverse,List.length_drop]
      omega
    · intro i old new
      cases i with
      | zero => simp [PairedPath.support,reverseAfterNew,changedVertex]
      | succ i =>
        have lengthSupport : P.support.length=2*P.pairs := by simp [PairedPath.support]
        have position : 1+((P.support.drop 1).length-1-i)=2*P.pairs-(i+1) := by
          rw [List.length_drop,lengthSupport]
          have bound : i+1<2*P.pairs := by simpa [PairedPath.support,reverseAfterNew] using old
          omega
        simp only [PairedPath.support,List.getElem_ofFn,reverseAfterNew,changedVertex,dif_neg (Nat.succ_ne_zero i),
          List.getElem_cons_succ,List.getElem_reverse,List.getElem_drop]
        apply congrArg P.path.vertex
        exact Fin.ext (by simpa [lengthSupport,PairedPath.support,List.length_drop] using position.symm)
  rw [equal]
  exact (List.reverse_perm _).cons x

structure Exchange {V : Type u} [Fintype V] {G : SimpleGraph V} {side : V → Bool}
    (L : Least G side) (x : V) where
  next : Least G side
  starts : first next.result.here=x
  ends : last next.result.here=initialTrue L.result.here
  pairs : next.result.here.pairs=L.result.here.pairs
  sameBlockTail : next.result.here.support.Perm (x::L.result.here.support.drop 1)
  track : ∀ v,v∈supports next.best.current.paths ↔
    v=x ∨ (v∈supports L.best.current.paths ∧ v≠first L.result.here)

theorem exchange {V : Type u} [Fintype V] {G : SimpleGraph V} {side : V → Bool}
    (proper : ∀ x y,G.Adj x y → side x≠side y) (L : Least G side)
    (x : V) (inResidue : x∈leftover L.best.current false) (edge : G.Adj x (last L.result.here)) :
    Nonempty (Exchange L x) := by
  classical
  let P := L.result.here
  let tail := P.support.drop 1
  have oldStart : P.support=first P::tail := split_first_support P
  obtain ⟨xSide,fresh⟩ := (leftover_iff L.best.current false x).1 inResidue
  have used : P.support⊆supports L.best.current.paths := by
    intro v h
    exact List.mem_flatMap.2 ⟨P,by simp [P,L.result.place],h⟩
  have xNotP : x∉P.support := fun h => fresh (used h)
  let Q := reverseAfterNew P x xSide xNotP edge
  have Qsupport := same_tail P x xSide xNotP edge
  let rest := supports L.result.before++tail++supports L.result.later
  let a := first P
  have aPerm : (supports L.best.current.paths).Perm (a::rest) := by
    rw [L.result.place]
    simp only [supports,List.flatMap_append,List.flatMap_cons]
    change (List.flatMap PairedPath.support L.result.before++(P.support++supports L.result.later)).Perm (a::rest)
    rw [oldStart,List.cons_append]
    change (supports L.result.before++a::(tail++supports L.result.later)).Perm (a::rest)
    simpa only [rest,List.append_assoc] using
      (List.perm_middle (a := a) (l₁ := supports L.result.before) (l₂ := tail++supports L.result.later))
  have xPerm : (supports (L.result.before++Q::L.result.later)).Perm (x::rest) := by
    have replace := (Qsupport.append_right (supports L.result.later)).append_left (supports L.result.before)
    have move : (supports L.result.before++x::(tail++supports L.result.later)).Perm (x::rest) := by
      simpa only [rest,List.append_assoc] using
        (List.perm_middle (a := x) (l₁ := supports L.result.before) (l₂ := tail++supports L.result.later))
    simpa only [supports,List.flatMap_append,List.flatMap_cons,List.cons_append,List.append_assoc]
      using replace.trans (by simpa only [List.cons_append] using move)
  have unrepeat := List.nodup_cons.1 (aPerm.nodup_iff.1 L.best.current.disjoint)
  have newOnce : (x::rest).Nodup := List.nodup_cons.2
    ⟨fun h => fresh (aPerm.mem_iff.2 (List.mem_cons_of_mem a h)),unrepeat.2⟩
  let packed : Packing G side :=
    ⟨L.result.before++Q::L.result.later,xPerm.nodup_iff.2 newOnce⟩
  have profiles : packed.sizes=L.best.current.sizes := by
    simp [Packing.sizes,packed,L.result.place,Q,reverseAfterNew,P]
  have totals : packed.total=L.best.current.total := congrArg List.sum profiles
  let next : Best G side :=
    ⟨packed,fun S => totals.symm ▸ L.best.covering S,by
      intro S pre oldTail newTail old new tie first second
      exact L.best.first_change S pre oldTail newTail old new (tie.trans totals)
        (profiles.symm.trans first) second⟩
  have newPlace : next.current.paths=L.result.before++Q::L.result.later := rfl
  have tracks (v : V) : v∈supports next.current.paths ↔ v=x ∨
      (v∈supports L.best.current.paths ∧ v≠a) := by
    rw [xPerm.mem_iff,List.mem_cons,aPerm.mem_iff,List.mem_cons]
    have noA (present : v∈rest) : v≠a := fun same => unrepeat.1 (same ▸ present)
    tauto
  have front := keep_front proper L next Q newPlace (fun y label noOld yes =>
    ((tracks y).1 yes).elim
      (fun same => by rw [same,xSide] at label;cases label)
      (fun previous => noOld previous.1))
  have aFresh : a∉supports next.current.paths := by
    intro h
    rcases (tracks a).1 h with same|old
    · exact fresh (same ▸ used (first_member P))
    exact old.2 rfl
  have firstAt : first Q=x := by simp [Q,reverseAfterNew,changedVertex,first]
  have lastAt : last Q=initialTrue P := by
    have pos := P.positive
    have nonzero : 2*P.pairs-1≠0 := by omega
    have exactPos : 2*P.pairs-(2*P.pairs-1)=1 := by omega
    simpa [Q,reverseAfterNew,changedVertex,last,initialTrue,nonzero,exactPos]
  let f : Fin Q.pairs := ⟨Q.pairs-1,by have := Q.positive;omega⟩
  have toA : G.Adj (ySlot Q f) a := by
    have endAt : ySlot Q f=last Q := by
      apply congrArg Q.path.vertex
      exact Fin.ext (by dsimp only [f];have := Q.positive;omega)
    rw [endAt,lastAt]
    exact (old_first_edge P).symm
  let z : Fin Q.pairs := ⟨0,Q.positive⟩
  have returns : Forward a (Q::L.result.later) (first Q) :=
    Forward.stop Q L.result.later z f (Nat.zero_le _) toA
  have aSide : a∈leftover next.current false :=
    (leftover_iff next.current false a).2 ⟨first_part P,aFresh⟩
  let ready : Returning next L.index :=
    ⟨L.result.before,Q,L.result.later,newPlace,L.result.atIndex,a,aSide,returns⟩
  let M : Least G side := ⟨next,front,L.index,ready,L.least⟩
  exact ⟨⟨M,firstAt,lastAt,rfl,Qsupport,tracks⟩⟩

#check exchange
#print axioms exchange

end Erdos556External.BipartiteLeastExchange
