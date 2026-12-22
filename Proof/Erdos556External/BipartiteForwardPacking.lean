module
public meta import Lean.PrivateName
import all Erdos556External.BipartitePackedSplices
import Lean

/-! Christian Hissibini. Realise the forward alternating segments
in GRS (F) as one path and a partition of the old vertices.
The two exterior ends, when available, increase the packed order. -/
namespace Erdos556External.BipartiteForwardPacking

open SimpleGraph Erdos556.OddWindows BipartiteMaximumPathPacking
open BipartitePackingResidue BipartitePackedSplices
set_option autoImplicit false
universe u

macro "packingResidueFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.BipartitePackingResidue name.getId))

macro "forwardSpliceFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.BipartitePackedSplices name.getId))

abbrev xSlot {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) (i : Fin P.pairs) : V :=
  P.path.vertex ⟨2*i.val,by have := i.isLt;omega⟩

abbrev ySlot {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) (i : Fin P.pairs) : V :=
  P.path.vertex ⟨2*i.val+1,by have := i.isLt;omega⟩

inductive Forward {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (target : V) : List (PairedPath G side) → V → Prop
  | skip (P : PairedPath G side) {rest start} :
    Forward target rest start → Forward target (P::rest) start
  | stop (P : PairedPath G side) (rest : List (PairedPath G side)) (i j : Fin P.pairs) :
    i.val≤j.val → G.Adj (ySlot P j) target → Forward target (P::rest) (xSlot P i)
  | jump (P : PairedPath G side) {rest next} (i j : Fin P.pairs) :
    i.val≤j.val → G.Adj (ySlot P j) next → Forward target rest next →
      Forward target (P::rest) (xSlot P i)

private structure Pieces {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) (i j : Fin P.pairs) where
  beforeSlice : List (PairedPath G side)
  middle : PairedPath G side
  suffix : List (PairedPath G side)
  starts : first middle=xSlot P i
  finishes : last middle=ySlot P j
  covers : supports beforeSlice++middle.support++supports suffix=P.support

private def split_path {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) (i j : Fin P.pairs) (order : i.val≤j.val) : Pieces P i j := by
  have jl := j.isLt
  let beforeSlice := chunk P 0 i.val (by omega)
  let width := j.val-i.val+1
  let mid := slice P i.val width (by dsimp only [width];omega) (by dsimp only [width];omega)
  let suffix := chunk P (j.val+1) (P.pairs-(j.val+1)) (by omega)
  refine ⟨beforeSlice,mid,suffix,?_,?_,?_⟩
  · apply congrArg P.path.vertex
    exact Fin.ext (Nat.add_zero _)
  · apply congrArg P.path.vertex
    apply Fin.ext
    change 2*i.val+(2*width-1)=2*j.val+1
    dsimp only [width]
    omega
  · rw [show supports beforeSlice=P.support.take (2*i.val) by
      simpa only [Nat.mul_zero,List.drop_zero] using chunk_support P 0 i.val (by omega)]
    rw [show mid.support=(P.support.drop (2*i.val)).take (2*width) from slice_support P _ _ _ _]
    rw [show supports suffix=(P.support.drop (2*(j.val+1))).take (2*(P.pairs-(j.val+1)))
      from chunk_support P _ _ _]
    have full : (P.support.drop (2*(j.val+1))).length≤2*(P.pairs-(j.val+1)) := by
      simp only [PairedPath.support,List.length_ofFn,List.length_drop]
      omega
    rw [List.take_of_length_le full]
    have split : 2*i.val+2*width=2*(j.val+1) := by dsimp only [width];omega
    have rest : (P.support.drop (2*i.val)).drop (2*width)=P.support.drop (2*(j.val+1)) := by
      rw [List.drop_drop,split]
    rw [←rest]
    simp only [List.append_assoc,List.take_append_drop]

/-- Keep every old packed vertex while extracting the actual route.
The remaining vertices still form a disjoint list of paired paths. -/
theorem realise {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    {target start : V} {paths : List (PairedPath G side)}
    (plan : Forward target paths start) (once : (supports paths).Nodup) :
    ∃ P : PairedPath G side,∃ rest : List (PairedPath G side),first P=start ∧
      G.Adj (last P) target ∧ (P.support++supports rest).Perm (supports paths) := by
  induction plan with
  | @skip old rest start plan ih =>
    have separated : (old.support++supports rest).Nodup := once
    obtain ⟨P,leftover,startNow,hit,preserve⟩ := ih (List.nodup_append.1 separated).2.1
    refine ⟨P,old::leftover,startNow,hit,?_⟩
    have move : (P.support++old.support).Perm (old.support++P.support) := List.perm_append_comm
    have rearranged := (move.append_right (supports leftover)).trans
      (by simpa only [List.append_assoc] using preserve.append_left old.support)
    simpa only [supports,List.flatMap_cons,List.append_assoc] using rearranged
  | stop old rest i j order hit =>
    let split := split_path old i j order
    refine ⟨split.middle,split.beforeSlice++split.suffix++rest,split.starts,?_,?_⟩
    · rw [split.finishes]
      exact hit
    have move : (split.middle.support++supports split.beforeSlice).Perm
        (supports split.beforeSlice++split.middle.support) := List.perm_append_comm
    have cover := move.append_right (supports split.suffix++supports rest)
    change (split.middle.support++supports (split.beforeSlice++split.suffix++rest)).Perm
      (old.support++supports rest)
    rw [←split.covers]
    simpa only [supports,List.flatMap_append,List.append_assoc] using cover
  | @jump old rest next i j order edge later ih =>
    have separated : (old.support++supports rest).Nodup := once
    obtain ⟨P,leftover,startNext,hit,preserve⟩ := ih (List.nodup_append.1 separated).2.1
    let split := split_path old i j order
    have apart : ∀ a b,split.middle.path.vertex a≠P.path.vertex b := by
      intro a b same
      have oldPart : split.middle.path.vertex a∈old.support := by
        rw [←split.covers]
        have here : split.middle.path.vertex a∈split.middle.support := List.mem_ofFn.2 ⟨a,rfl⟩
        simp [here]
      have otherPart : P.path.vertex b∈supports rest :=
        preserve.mem_iff.1 (List.mem_append_left _ (List.mem_ofFn.2 ⟨b,rfl⟩))
      exact (List.nodup_append.1 separated).2.2 _ oldPart _ otherPart same
    have connect : G.Adj (last split.middle) (first P) := by
      rw [split.finishes,startNext]
      exact edge
    let route := join split.middle P apart connect
    have routeSupport := join_support split.middle P apart connect
    have begins : first route=first split.middle := by
      have atZero : 0<2*split.middle.pairs := by have := split.middle.positive;omega
      change ((forwardSpliceFact% Erdos556External.BipartitePackedSplices.joinedPath)
        split.middle P apart connect).vertex ⟨0,by omega⟩=first split.middle
      rw [(forwardSpliceFact% Erdos556External.BipartitePackedSplices.joinedVertex_value),dite_eq_left atZero]
    have finish : last route=last P := by
      have routeCount : route.pairs=split.middle.pairs+P.pairs := rfl
      have interval : ¬2*route.pairs-1<2*split.middle.pairs := by
        rw [routeCount]
        have := P.positive
        omega
      have position : 2*route.pairs-1-2*split.middle.pairs=2*P.pairs-1 := by
        rw [routeCount]
        have := P.positive
        omega
      change ((forwardSpliceFact% Erdos556External.BipartitePackedSplices.joinedPath)
        split.middle P apart connect).vertex ⟨2*route.pairs-1,by have := route.positive;omega⟩=last P
      rw [(forwardSpliceFact% Erdos556External.BipartitePackedSplices.joinedVertex_value),dif_neg interval]
      exact congrArg P.path.vertex (Fin.ext position)
    refine ⟨route,split.beforeSlice++split.suffix++leftover,begins.trans split.starts,finish.symm ▸ hit,?_⟩
    change (route.support++supports (split.beforeSlice++split.suffix++leftover)).Perm (supports (old::rest))
    rw [routeSupport]
    simp only [supports,List.flatMap_cons,List.flatMap_append]
    have a : ((split.middle.support++P.support)++(supports split.beforeSlice++supports split.suffix)).Perm
        ((supports split.beforeSlice++split.middle.support++supports split.suffix)++P.support) := by
      have one : (P.support++(supports split.beforeSlice++supports split.suffix)).Perm
          ((supports split.beforeSlice++supports split.suffix)++P.support) := List.perm_append_comm
      have two : (split.middle.support++supports split.beforeSlice).Perm
          (supports split.beforeSlice++split.middle.support) := List.perm_append_comm
      simpa only [List.append_assoc] using (one.append_left split.middle.support).trans
        (by simpa only [List.append_assoc] using two.append_right (supports split.suffix++P.support))
    have b := a.append_right (supports leftover)
    rw [split.covers] at b
    simpa only [supports,List.append_assoc] using
      b.trans (by simpa only [supports,List.append_assoc] using preserve.append_left old.support)

theorem lift_prefix {V : Type u} {G : SimpleGraph V} {side : V → Bool} {x a : V}
    (pre : List (PairedPath G side)) {rest : List (PairedPath G side)} (plan : Forward x rest a) :
    Forward x (pre++rest) a := by
  induction pre with
  | nil => exact plan
  | cons p ps ih => exact Forward.skip p ih

/-- GRS (F). A first vertex which can reach a residual first-side
vertex along forward packed segments has no residual second-side neighbour. -/
theorem no_opposite_residual {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (proper : ∀ x y,G.Adj x y → side x≠side y) (best : Best G side)
    {x a y : V} (freshX : x∉supports best.current.paths) (freshY : y∉supports best.current.paths)
    (plan : Forward x best.current.paths a) : ¬G.Adj a y := by
  intro edge
  obtain ⟨P,rest,starts,hit,preserve⟩ := realise plan best.current.disjoint
  have uses {v : V} (inside : v∈P.support) : v∈supports best.current.paths :=
    preserve.mem_iff.1 (List.mem_append_left _ inside)
  have xOut : x∉P.support := fun inside => freshX (uses inside)
  have yOut : y∉P.support := fun inside => freshY (uses inside)
  have rightEdge : G.Adj (first P) y := starts.symm ▸ edge
  have X : side x=false := by
    cases marks : side x
    · rfl
    · exact False.elim (proper _ _ hit ((last_part P).trans marks.symm))
  have Y : side y=true := by
    cases marks : side y
    · exact False.elim (proper _ _ rightEdge ((first_part P).trans marks.symm))
    · rfl
  have different : x≠y := fun h => by rw [h,Y] at X;cases X
  let enlarged := (packingResidueFact% Erdos556External.BipartitePackingResidue.growBoth)
    P X Y xOut yOut hit.symm rightEdge
  have adds := (packingResidueFact% Erdos556External.BipartitePackingResidue.growth_support)
    P X Y xOut yOut hit.symm rightEdge
  have raised : (supports (enlarged::rest)).Perm (x::y::supports best.current.paths) :=
    (adds.append_right (supports rest)).trans (by simpa only [List.cons_append] using (preserve.cons y).cons x)
  have unique : (x::y::supports best.current.paths).Nodup :=
    List.nodup_cons.2 ⟨by simpa only [List.mem_cons,not_or] using ⟨different,freshX⟩,
      List.nodup_cons.2 ⟨freshY,best.current.disjoint⟩⟩
  let larger : Packing G side := ⟨enlarged::rest,raised.nodup_iff.2 unique⟩
  have count := raised.length_eq
  simp only [List.length_cons] at count
  change (supports larger.paths).length=(supports best.current.paths).length+1+1 at count
  rw [larger.support_length,best.current.support_length] at count
  have cap := best.covering larger
  omega

#check realise
#print axioms realise
#check no_opposite_residual
#print axioms no_opposite_residual

end Erdos556External.BipartiteForwardPacking
