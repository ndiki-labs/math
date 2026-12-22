module
public meta import Lean.PrivateName
import all Erdos556External.BipartitePackingResidue
import all Erdos556External.TwoPathJoin
import Lean

/-! Christian Hissibini. Actual intervals and two-path replacements
in the lexicographically maximal GRS packing. -/
namespace Erdos556External.BipartitePackedSplices

open SimpleGraph Erdos556.OddWindows BipartiteMaximumPathPacking BipartitePackingResidue
set_option autoImplicit false
universe u

macro "packingPathFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathJoin name.getId))

def slice {V : Type u} {G : SimpleGraph V} {side : V → Bool} (P : PairedPath G side)
    (start width : Nat) (positive : 0<width) (inside : start+width≤P.pairs) : PairedPath G side where
  pairs := width
  positive := positive
  path :=
    { vertex := fun i => P.path.vertex ⟨2*start+i.val,by have := i.isLt;omega⟩
      injective := by
        intro a b same
        have h := congrArg Fin.val (P.path.injective same)
        change 2*start+a.val=2*start+b.val at h
        exact Fin.ext (by omega)
      step := by
        intro i
        have h := i.isLt
        exact P.path.step ⟨2*start+i.val,by omega⟩ }
  phase := by
    intro i
    have h := i.isLt
    have shifted := P.phase ⟨2*start+i.val,by omega⟩
    have parity : (2*start+i.val)%2=i.val%2 := by omega
    simpa only [parity] using shifted

theorem slice_support {V : Type u} {G : SimpleGraph V} {side : V → Bool} (P : PairedPath G side)
    (start width : Nat) (positive : 0<width) (inside : start+width≤P.pairs) :
    (slice P start width positive inside).support=(P.support.drop (2*start)).take (2*width) := by
  apply List.ext_getElem
  · simp only [PairedPath.support,List.length_ofFn,List.length_take,List.length_drop,slice]
    omega
  · intro i left right
    simp only [PairedPath.support,List.getElem_ofFn,List.getElem_take,List.getElem_drop,slice] <;> congr 1

def chunk {V : Type u} {G : SimpleGraph V} {side : V → Bool} (P : PairedPath G side)
    (start width : Nat) (inside : start+width≤P.pairs) : List (PairedPath G side) :=
  if positive : 0<width then [slice P start width positive inside] else []

theorem chunk_support {V : Type u} {G : SimpleGraph V} {side : V → Bool} (P : PairedPath G side)
    (start width : Nat) (inside : start+width≤P.pairs) :
    supports (chunk P start width inside)=(P.support.drop (2*start)).take (2*width) := by
  unfold chunk
  split
  · simp only [supports,List.flatMap_cons,List.flatMap_nil,List.append_nil,slice_support]
  · have zero : width=0 := by omega
    simp [supports,zero]

private def joinedPath {V : Type u} {G : SimpleGraph V} {side : V → Bool} (P Q : PairedPath G side)
    (separate : ∀ i j,P.path.vertex i≠Q.path.vertex j) (bridge : G.Adj (last P) (first Q)) :
    Path G.Adj (2*P.pairs+2*Q.pairs) :=
  (packingPathFact% Erdos556External.TwoPathJoin.concatenate)
    (by have := P.positive;omega) (by have := Q.positive;omega) P.path Q.path separate bridge

private theorem joinedVertex_value {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P Q : PairedPath G side) (separate : ∀ i j,P.path.vertex i≠Q.path.vertex j)
    (bridge : G.Adj (last P) (first Q)) (i : Fin (2*P.pairs+2*Q.pairs)) :
    (joinedPath P Q separate bridge).vertex i=
      if early : i.val<2*P.pairs then P.path.vertex ⟨i.val,early⟩
      else Q.path.vertex ⟨i.val-2*P.pairs,by have := i.isLt;omega⟩ := rfl

def join {V : Type u} {G : SimpleGraph V} {side : V → Bool} (P Q : PairedPath G side)
    (separate : ∀ i j,P.path.vertex i≠Q.path.vertex j) (bridge : G.Adj (last P) (first Q)) :
    PairedPath G side := by
  let r := joinedPath P Q separate bridge
  have length : 2*P.pairs+2*Q.pairs=2*(P.pairs+Q.pairs) := by omega
  let castBack (i : Fin (2*(P.pairs+Q.pairs))) : Fin (2*P.pairs+2*Q.pairs) := i.cast length.symm
  have castOne : Function.Injective castBack := by
    intro i j same
    apply Fin.ext
    exact congrArg (fun k : Fin (2*P.pairs+2*Q.pairs) => k.val) same
  refine ⟨P.pairs+Q.pairs,by have := P.positive;omega,
    ⟨fun i => r.vertex (castBack i),r.injective.comp castOne,?_⟩,?_⟩
  · intro i
    have h := i.isLt
    exact r.step ⟨i.val,by omega⟩
  · intro i
    have bound := i.isLt
    change side (r.vertex (castBack i))=_
    rw [show r.vertex (castBack i)=_ from joinedVertex_value P Q separate bridge (castBack i)]
    by_cases early : i.val<2*P.pairs
    · simpa only [castBack,Fin.val_cast,dif_pos early] using P.phase ⟨i.val,early⟩
    have parity : (i.val-2*P.pairs)%2=i.val%2 := by omega
    simpa only [castBack,Fin.val_cast,dif_neg early,parity] using
      Q.phase ⟨i.val-2*P.pairs,by omega⟩

private theorem ofFn_index_cast {V : Type u} {m n : Nat} (size : m=n) (f : Fin m → V) :
    List.ofFn (fun i : Fin n => f (i.cast size.symm))=List.ofFn f := by
  subst n
  rfl

theorem join_support {V : Type u} {G : SimpleGraph V} {side : V → Bool} (P Q : PairedPath G side)
    (separate : ∀ i j,P.path.vertex i≠Q.path.vertex j) (bridge : G.Adj (last P) (first Q)) :
    (join P Q separate bridge).support=P.support++Q.support := by
  let r := joinedPath P Q separate bridge
  have size : 2*P.pairs+2*Q.pairs=2*(P.pairs+Q.pairs) := by omega
  change List.ofFn (fun i : Fin (2*(P.pairs+Q.pairs)) => r.vertex (i.cast size.symm)) =
    List.ofFn P.path.vertex++List.ofFn Q.path.vertex
  rw [ofFn_index_cast size,List.ofFn_add]
  have left : (fun i : Fin (2*P.pairs) =>
      r.vertex (i.castLE (Nat.le_add_right (2*P.pairs) (2*Q.pairs))))=P.path.vertex := by
    funext i
    change (joinedPath P Q separate bridge).vertex _=P.path.vertex i
    rw [joinedVertex_value]
    exact dite_eq_left i.isLt
  have right : (fun i : Fin (2*Q.pairs) => r.vertex (i.natAdd (2*P.pairs)))=Q.path.vertex := by
    funext i
    change (joinedPath P Q separate bridge).vertex _=Q.path.vertex i
    rw [joinedVertex_value]
    have late : ¬ (i.natAdd (2*P.pairs)).val < 2*P.pairs := by
      change ¬ (2*P.pairs+i.val < 2*P.pairs)
      omega
    rw [dite_eq_right late]
    apply congrArg Q.path.vertex
    apply Fin.ext
    change 2*P.pairs+i.val-2*P.pairs=i.val
    omega
  rw [left,right]

private theorem packing_reassoc {A : Type u} (pre : List A) (x : A) (mid post : List A) :
    (pre++(x::mid))++post=pre++(x::(mid++post)) := by
  rw [List.append_assoc]
  rfl

private theorem no_growth {V : Type u} {G : SimpleGraph V} {side : V → Bool} (best : Best G side)
    (before oldTail newTail : List (PairedPath G side)) (P Q : PairedPath G side)
    (place : best.current.paths=before++P::oldTail)
    (sameVertices : (supports (before++Q::newTail)).Perm (supports best.current.paths)) :
    Q.pairs≤P.pairs := by
  let replaced : Packing G side := ⟨before++Q::newTail,sameVertices.nodup_iff.2 best.current.disjoint⟩
  have lengths := sameVertices.length_eq
  change (supports replaced.paths).length=(supports best.current.paths).length at lengths
  rw [replaced.support_length,best.current.support_length] at lengths
  have total : replaced.total=best.current.total := by omega
  have earlier : best.current.sizes=(before.map PairedPath.pairs)++P.pairs::(oldTail.map PairedPath.pairs) := by
    simp [Packing.sizes,place]
  have later : replaced.sizes=(before.map PairedPath.pairs)++Q.pairs::(newTail.map PairedPath.pairs) := by
    simp [Packing.sizes,replaced]
  exact best.first_change replaced _ _ _ _ _ total earlier later

private theorem original_apart {V : Type u} {G : SimpleGraph V} {side : V → Bool} (best : Best G side)
    (pre mid post : List (PairedPath G side)) (P Q : PairedPath G side)
    (place : best.current.paths=pre++P::mid++Q::post) :
    ∀ i j,P.path.vertex i≠Q.path.vertex j := by
  have clear := best.current.disjoint
  rw [place] at clear
  simp only [supports,List.flatMap_append,List.flatMap_cons,List.append_assoc] at clear
  have sides := (List.nodup_append.1 (List.nodup_append.1 clear).2.1).2.2
  intro i j same
  exact sides (P.path.vertex i) (List.mem_ofFn.2 ⟨i,rfl⟩) (Q.path.vertex j)
    (List.mem_append_right _ (by
      exact List.mem_append_left _ (List.mem_ofFn.2 ⟨j,rfl⟩))) same

private theorem cover_split {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) (j : Nat) (early : j<P.pairs) :
    let sliceRight := slice P j (P.pairs-j) (by omega) (by omega)
    supports (chunk P 0 j (by omega))++sliceRight.support=P.support := by
  dsimp only
  rw [chunk_support,slice_support]
  have size : P.support.length=2*P.pairs := by simp [PairedPath.support]
  have dropSize : (P.support.drop (2*j)).length≤2*(P.pairs-j) := by rw [List.length_drop,size];omega
  rw [show 2*0=0 by omega,List.drop_zero,List.take_of_length_le dropSize,List.take_append_drop]

/-- The last vertex of an earlier path has no edge to any false-side
vertex of a later path. This is the first orientation of GRS (B). -/
theorem no_last_to_later {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (best : Best G side) (pre mid post : List (PairedPath G side)) (P Q : PairedPath G side)
    (place : best.current.paths=pre++P::mid++Q::post)
    (j : Fin Q.pairs) : ¬G.Adj (last P) (Q.path.vertex ⟨2*j.val,by have := j.isLt;omega⟩) := by
  intro edge
  have inRange := j.isLt
  let suffix := slice Q j.val (Q.pairs-j.val) (by omega) (by omega)
  have suffixSize : suffix.pairs=Q.pairs-j.val := rfl
  let beforeSlice := chunk Q 0 j.val (by omega)
  have apart : ∀ i t,P.path.vertex i≠suffix.path.vertex t := by
    intro i t
    exact original_apart best pre mid post P Q place i ⟨2*j.val+t.val,by have := t.isLt;omega⟩
  have link : G.Adj (last P) (first suffix) := by simpa [suffix,slice,first] using edge
  let combined := join P suffix apart link
  have combine : combined.support=P.support++suffix.support := join_support P suffix apart link
  have splitQ : supports beforeSlice++suffix.support=Q.support := cover_split Q j.val inRange
  have move : (suffix.support++(supports mid++supports beforeSlice)).Perm
      ((supports mid++supports beforeSlice)++suffix.support) := List.perm_append_comm
  have equivalent :
      (supports (pre++combined::mid++beforeSlice++post)).Perm (supports best.current.paths) := by
    rw [place]
    simp only [supports,List.flatMap_append,List.flatMap_cons] at *
    rw [combine,←splitQ]
    simpa only [List.append_assoc] using
      (move.append_right (List.flatMap PairedPath.support post)).append_left
        (List.flatMap PairedPath.support pre++P.support)
  have first := no_growth best pre (mid++Q::post) (mid++beforeSlice++post) P combined
    (place.trans (packing_reassoc pre P mid (Q::post)))
    (by rw [packing_reassoc pre combined mid beforeSlice,
      packing_reassoc pre combined (mid++beforeSlice) post] at equivalent
        exact equivalent)
  change P.pairs+(Q.pairs-j.val)≤P.pairs at first
  omega

/-- An earlier first vertex has no edge to any true-side vertex
of a later path. This supplies the opposite orientation of (B). -/
theorem no_first_to_later {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (best : Best G side) (pre mid post : List (PairedPath G side)) (P Q : PairedPath G side)
    (place : best.current.paths=pre++P::mid++Q::post)
    (j : Fin Q.pairs) : ¬G.Adj (first P) (Q.path.vertex ⟨2*j.val+1,by have := j.isLt;omega⟩) := by
  intro edge
  have jLt := j.isLt
  let beforeSlice := slice Q 0 (j.val+1) (by omega) (by omega)
  have beforeSize : beforeSlice.pairs=j.val+1 := rfl
  let suffix := chunk Q (j.val+1) (Q.pairs-(j.val+1)) (by omega)
  have apart : ∀ i t,beforeSlice.path.vertex i≠P.path.vertex t := by
    intro i t equal
    exact original_apart best pre mid post P Q place t
      ⟨i.val,by have := i.isLt;omega⟩ (by simpa [beforeSlice,slice] using equal.symm)
  have link : G.Adj (last beforeSlice) (first P) := by
    have index : 2*(j.val+1)-1=2*j.val+1 := by omega
    simpa [last,beforeSlice,slice,index] using edge.symm
  let combined := join beforeSlice P apart link
  have combine : combined.support=beforeSlice.support++P.support := join_support beforeSlice P apart link
  have splitQ : beforeSlice.support++supports suffix=Q.support := by
    rw [show beforeSlice.support=(Q.support.take (2*(j.val+1))) by
      simpa only [Nat.mul_zero,List.drop_zero] using slice_support Q 0 (j.val+1) (by omega) (by omega),
      show supports suffix=(Q.support.drop (2*(j.val+1))).take (2*(Q.pairs-(j.val+1))) by
        exact chunk_support Q (j.val+1) (Q.pairs-(j.val+1)) (by omega)]
    have count : (Q.support.drop (2*(j.val+1))).length≤2*(Q.pairs-(j.val+1)) := by
      simp only [PairedPath.support,List.length_drop,List.length_ofFn]
      omega
    rw [List.take_of_length_le count,List.take_append_drop]
  have move : (beforeSlice.support++(P.support++supports mid)).Perm
      ((P.support++supports mid)++beforeSlice.support) := List.perm_append_comm
  have equivalent :
      (supports (pre++combined::mid++suffix++post)).Perm (supports best.current.paths) := by
    rw [place]
    simp only [supports,List.flatMap_append,List.flatMap_cons] at *
    rw [combine,←splitQ]
    simpa only [List.append_assoc] using
      (move.append_right (List.flatMap PairedPath.support suffix++List.flatMap PairedPath.support post)).append_left
        (List.flatMap PairedPath.support pre)
  have larger := no_growth best pre (mid++Q::post) (mid++suffix++post) P combined
    (place.trans (packing_reassoc pre P mid (Q::post)))
    (by rw [packing_reassoc pre combined mid suffix,
      packing_reassoc pre combined (mid++suffix) post] at equivalent
        exact equivalent)
  change j.val+1+P.pairs≤P.pairs at larger
  omega

/-- The terminal vertex of a later path avoids the first Q.pairs
false-side vertices of the earlier path. This is GRS property (D). -/
theorem early_indices_avoid_later_end {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (best : Best G side) (pre mid post : List (PairedPath G side)) (P Q : PairedPath G side)
    (place : best.current.paths=pre++P::mid++Q::post)
    (j : Fin P.pairs) (early : j.val<Q.pairs) :
    ¬G.Adj (last Q) (P.path.vertex ⟨2*j.val,by have := j.isLt;omega⟩) := by
  intro edge
  have jLt := j.isLt
  let suffix := slice P j.val (P.pairs-j.val) (by omega) (by omega)
  have suffixSize : suffix.pairs=P.pairs-j.val := rfl
  let beforeSlice := chunk P 0 j.val (by omega)
  have apart : ∀ i t,Q.path.vertex i≠suffix.path.vertex t := by
    intro i t equal
    exact original_apart best pre mid post P Q place ⟨2*j.val+t.val,by have := t.isLt;omega⟩ i equal.symm
  have link : G.Adj (last Q) (first suffix) := by simpa [suffix,slice,first] using edge
  let combined := join Q suffix apart link
  have combine : combined.support=Q.support++suffix.support := join_support Q suffix apart link
  have splitP : supports beforeSlice++suffix.support=P.support := cover_split P j.val jLt
  have moveQ : (Q.support++(suffix.support++supports mid++supports beforeSlice)).Perm
      ((suffix.support++supports mid++supports beforeSlice)++Q.support) := List.perm_append_comm
  have movePrefix : ((suffix.support++supports mid)++supports beforeSlice).Perm
      (supports beforeSlice++(suffix.support++supports mid)) := List.perm_append_comm
  have equivalent :
      (supports (pre++combined::mid++beforeSlice++post)).Perm (supports best.current.paths) := by
    rw [place]
    simp only [supports,List.flatMap_append,List.flatMap_cons] at *
    rw [combine,←splitP]
    have first := moveQ.append_right (List.flatMap PairedPath.support post)
    have next := movePrefix.append_right
      (Q.support++List.flatMap PairedPath.support post)
    have moves :
        (Q.support++suffix.support++List.flatMap PairedPath.support mid++
          List.flatMap PairedPath.support beforeSlice++List.flatMap PairedPath.support post).Perm
          (List.flatMap PairedPath.support beforeSlice++suffix.support++List.flatMap PairedPath.support mid++
            Q.support++List.flatMap PairedPath.support post) := by
      have step := first.trans (by simpa only [List.append_assoc] using next)
      simpa only [List.append_assoc] using step
    simpa only [List.append_assoc] using moves.append_left (List.flatMap PairedPath.support pre)
  have larger := no_growth best pre (mid++Q::post) (mid++beforeSlice++post) P combined
    (place.trans (packing_reassoc pre P mid (Q::post)))
    (by rw [packing_reassoc pre combined mid beforeSlice,
      packing_reassoc pre combined (mid++beforeSlice) post] at equivalent
        exact equivalent)
  change Q.pairs+(P.pairs-j.val)≤P.pairs at larger
  omega

#check slice_support
#print axioms slice_support
#check no_last_to_later
#print axioms no_last_to_later
#check no_first_to_later
#print axioms no_first_to_later
#check early_indices_avoid_later_end
#print axioms early_indices_avoid_later_end

end Erdos556External.BipartitePackedSplices
