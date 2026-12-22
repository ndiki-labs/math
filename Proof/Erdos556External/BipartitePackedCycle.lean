module
import all Erdos556External.BipartitePackedSplices
import all Erdos556External.BipartiteJacksonCyclePositions

/-! Christian Hissibini. A closed packed path can start at any of
its first-side vertices or end at any of its second-side vertices.
The packing sees exactly the same support, size, and order profile. -/
namespace Erdos556External.BipartitePackedCycle

open SimpleGraph RamseyC9 Erdos556 Erdos556.OddWindows
open BipartiteMaximumPathPacking BipartitePackingResidue
open BipartiteJacksonCyclePositions (rotated rotated_once rotated_rim rotated_slot)
set_option autoImplicit false
universe u

abbrev Closed {V : Type u} {G : SimpleGraph V} {side : V → Bool} (P : PairedPath G side) :=
  G.Adj (last P) (first P)

theorem closed_rim {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) (close : Closed P) (i : Fin (2*P.pairs)) :
    G.Adj (P.path.vertex i) (P.path.vertex (Erdos556.next i)) := by
  have inRange := i.isLt
  have positive := P.positive
  by_cases lastSlot : i.val+1=2*P.pairs
  · have equal : i=⟨2*P.pairs-1,by omega⟩ := by
      apply Fin.ext
      change i.val=2*P.pairs-1
      omega
    have next : Erdos556.next i=⟨0,by omega⟩ := Fin.ext (by
      change (i.val+1)%(2*P.pairs)=0
      rw [lastSlot,Nat.mod_self])
    rw [next]
    rw [equal]
    exact close
  have next : Erdos556.next i=⟨i.val+1,by omega⟩ := by
    apply Fin.ext
    change (i.val+1)%(2*P.pairs)=i.val+1
    exact Nat.mod_eq_of_lt (by omega)
  rw [next]
  exact P.path.step ⟨i.val,by omega⟩

def rotate {V : Type u} {G : SimpleGraph V} {side : V → Bool} (P : PairedPath G side)
    (close : Closed P) (j : Fin P.pairs) : PairedPath G side := by
  let base : Fin (2*P.pairs) := ⟨2*j.val,by have := j.isLt;omega⟩
  let Q := rotated P.path.vertex base
  refine ⟨P.pairs,P.positive,⟨Q,rotated_once P.path.injective base,?_⟩,?_⟩
  · intro i
    let k : Fin (2*P.pairs) := ⟨i.val,by have := i.isLt;omega⟩
    have after : Erdos556.next k=⟨i.val+1,by have := i.isLt;omega⟩ := by
      apply Fin.ext
      change (i.val+1)%(2*P.pairs)=i.val+1
      exact Nat.mod_eq_of_lt (by have := i.isLt;omega)
    have edge := rotated_rim (closed_rim P close) base k
    rw [after] at edge
    exact edge
  · intro i
    have h := P.phase (cycleStep base i.val)
    have parity : ((cycleStep base i.val).val)%2=i.val%2 := by
      change ((2*j.val+i.val)%(2*P.pairs))%2=i.val%2
      rw [Nat.mod_mod_of_dvd _ (show 2∣2*P.pairs from ⟨P.pairs,rfl⟩)]
      omega
    simpa only [parity] using h

theorem rotate_support {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) (close : Closed P) (j : Fin P.pairs) :
    (rotate P close j).support.Perm P.support := by
  let b : Fin (2*P.pairs) := ⟨2*j.val,by have := j.isLt;omega⟩
  have shifted : Function.Injective (fun i : Fin (2*P.pairs) => cycleStep b i.val) := by
    simpa only [cycleStep,Nat.add_comm] using cycleRotation_injective b
  have onto := Finite.surjective_of_injective shifted
  apply (List.perm_ext_iff_of_nodup (rotate P close j).support_nodup P.support_nodup).2
  intro v
  constructor
  · intro occurs
    obtain ⟨i,rfl⟩ := List.mem_ofFn.1 occurs
    exact List.mem_ofFn.2 ⟨cycleStep b i.val,rfl⟩
  · intro occurs
    obtain ⟨i,rfl⟩ := List.mem_ofFn.1 occurs
    obtain ⟨j,found⟩ := onto i
    exact List.mem_ofFn.2 ⟨j,congrArg P.path.vertex found⟩

theorem rotate_first {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) (close : Closed P) (j : Fin P.pairs) :
    first (rotate P close j)=P.path.vertex ⟨2*j.val,by have := j.isLt;omega⟩ := by
  apply congrArg P.path.vertex
  apply Fin.ext
  change (2*j.val+0)%(2*P.pairs)=2*j.val
  simpa only [Nat.add_zero] using Nat.mod_eq_of_lt (by have := j.isLt;omega)

theorem rotate_last {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) (close : Closed P) (j : Fin P.pairs) :
    ∃ Q : PairedPath G side,Q.pairs=P.pairs ∧ Q.support.Perm P.support ∧
      last Q=P.path.vertex ⟨2*j.val+1,by have := j.isLt;omega⟩ := by
  let t : Fin P.pairs := Erdos556.next j
  have jt := j.isLt
  have positive := P.positive
  have finish : last (rotate P close t)=P.path.vertex ⟨2*j.val+1,by omega⟩ := by
    apply congrArg P.path.vertex
    apply Fin.ext
    change (2*((j.val+1)%P.pairs)+(2*P.pairs-1))%(2*P.pairs)=2*j.val+1
    by_cases wraps : j.val+1=P.pairs
    · rw [wraps,Nat.mod_self,Nat.mul_zero,Nat.zero_add,Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (show j.val+1<P.pairs by omega)]
      rw [show 2*(j.val+1)+(2*P.pairs-1)=2*j.val+1+2*P.pairs by omega]
      simp [Nat.add_mod,Nat.mod_eq_of_lt (by omega : 2*j.val+1<2*P.pairs)]
  exact ⟨rotate P close t,rfl,rotate_support P close t,finish⟩

/-- Replacing one path by the same-size traversal of precisely its old
vertices preserves both defining maximality properties of the packing. -/
theorem keep_best {V : Type u} {G : SimpleGraph V} {side : V → Bool} (best : Best G side)
    (pre post : List (PairedPath G side)) (P Q : PairedPath G side)
    (place : best.current.paths=pre++P::post)
    (same : Q.pairs=P.pairs) (support : Q.support.Perm P.support) :
    ∃ next : Best G side,next.current.paths=pre++Q::post ∧
      next.current.sizes=best.current.sizes ∧
      (supports next.current.paths).Perm (supports best.current.paths) := by
  have preserve : (supports (pre++Q::post)).Perm (supports best.current.paths) := by
    rw [place]
    simpa only [supports,List.flatMap_append,List.flatMap_cons] using
      (support.append_right (supports post)).append_left (supports pre)
  let replacement : Packing G side := ⟨pre++Q::post,preserve.nodup_iff.2 best.current.disjoint⟩
  have sizes : replacement.sizes=best.current.sizes := by simp [Packing.sizes,replacement,place,same]
  have total : replacement.total=best.current.total := congrArg List.sum sizes
  let next : Best G side :=
    ⟨replacement,fun R => total.symm ▸ best.covering R,by
      intro R head oldTail newTail old new count first second
      exact best.first_change R head oldTail newTail old new (count.trans total)
        (sizes.symm.trans first) second⟩
  exact ⟨next,rfl,sizes,preserve⟩

#check rotate_first
#print axioms rotate_first
#check rotate_last
#print axioms rotate_last
#check keep_best
#print axioms keep_best

end Erdos556External.BipartitePackedCycle
