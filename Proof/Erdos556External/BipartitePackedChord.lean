module
public meta import Lean.PrivateName
import all Erdos556External.BipartitePackedCycle
import Lean

/-! Christian Hissibini. GRS (E) opens a closed suffix at the actual
contact position and moves it across two paths of the packing. -/
namespace Erdos556External.BipartitePackedChord

open SimpleGraph BipartiteMaximumPathPacking BipartitePackingResidue
open BipartitePackedSplices BipartitePackedCycle
set_option autoImplicit false
universe u

macro "packedSpliceFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.BipartitePackedSplices name.getId))

/-- If the later path's last vertex contacts the earlier path, the
earlier last vertex has no chord to its first Q.pairs false-side slots. -/
theorem no_early_closing_chord {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (best : Best G side) (pre mid post : List (PairedPath G side)) (P Q : PairedPath G side)
    (place : best.current.paths=pre++P::mid++Q::post)
    (contact : Fin P.pairs)
    (linked : G.Adj (last Q) (P.path.vertex ⟨2*contact.val,by have := contact.isLt;omega⟩))
    (early : Fin P.pairs) (small : early.val<Q.pairs) :
    ¬G.Adj (last P) (P.path.vertex ⟨2*early.val,by have := early.isLt;omega⟩) := by
  intro closes
  have after : Q.pairs≤contact.val := by
    by_contra! ne
    exact early_indices_avoid_later_end best pre mid post P Q place contact ne linked
  have earlyLt := early.isLt
  have contactLt := contact.isLt
  let tail := slice P early.val (P.pairs-early.val) (by omega) (by omega)
  let remaining := chunk P 0 early.val (by omega)
  have ending : last tail=last P := by
    apply congrArg P.path.vertex
    apply Fin.ext
    change 2*early.val+(2*(P.pairs-early.val)-1)=2*P.pairs-1
    omega
  have beginning : first tail=P.path.vertex ⟨2*early.val,by omega⟩ := by
    apply congrArg P.path.vertex
    exact Fin.ext (Nat.add_zero _)
  have closed : Closed tail := by
    change G.Adj (last tail) (first tail)
    rw [ending,beginning]
    exact closes
  let start : Fin tail.pairs := ⟨contact.val-early.val,by dsimp [tail,slice];omega⟩
  let opened := rotate tail closed start
  have firstOpened : first opened=P.path.vertex ⟨2*contact.val,by omega⟩ := by
    rw [rotate_first]
    apply congrArg P.path.vertex
    apply Fin.ext
    change 2*early.val+2*(contact.val-early.val)=2*contact.val
    omega
  have oldSupport : opened.support.Perm tail.support := rotate_support tail closed start
  have apart : ∀ i j,Q.path.vertex i≠opened.path.vertex j := by
    intro i j equal
    have member : opened.path.vertex j∈opened.support := List.mem_ofFn.2 ⟨j,rfl⟩
    obtain ⟨r,hit⟩ := List.mem_ofFn.1 (oldSupport.mem_iff.1 member)
    have same : P.path.vertex ⟨2*early.val+r.val,by have := r.isLt;change r.val<2*(P.pairs-early.val) at this;omega⟩
        =Q.path.vertex i := hit.trans equal.symm
    exact (packedSpliceFact% Erdos556External.BipartitePackedSplices.original_apart)
      best pre mid post P Q place _ _ same
  have link : G.Adj (last Q) (first opened) := by rw [firstOpened];exact linked
  let combined := join Q opened apart link
  have joinParts : combined.support=Q.support++opened.support := join_support Q opened apart link
  have splitOld : supports remaining++tail.support=P.support :=
    (packedSpliceFact% Erdos556External.BipartitePackedSplices.cover_split) P early.val earlyLt
  have equivalent :
      (supports (pre++combined::mid++remaining++post)).Perm (supports best.current.paths) := by
    rw [place]
    simp only [supports,List.flatMap_append,List.flatMap_cons] at *
    rw [joinParts,←splitOld]
    let preVerts := List.flatMap PairedPath.support pre
    let middleVerts := List.flatMap PairedPath.support mid
    let leftoverVerts := List.flatMap PairedPath.support remaining
    let postVerts := List.flatMap PairedPath.support post
    have rotateWithin := (oldSupport.append_right (middleVerts++leftoverVerts++postVerts)).append_left
      (preVerts++Q.support)
    have moveQ : (Q.support++(tail.support++middleVerts++leftoverVerts)).Perm
        ((tail.support++middleVerts++leftoverVerts)++Q.support) := List.perm_append_comm
    have moveLeft : (tail.support++middleVerts++leftoverVerts).Perm
        (leftoverVerts++(tail.support++middleVerts)) := List.perm_append_comm
    have moves := (moveQ.append_right postVerts).trans
      (by simpa only [List.append_assoc] using moveLeft.append_right (Q.support++postVerts))
    exact (by
      simpa only [preVerts,middleVerts,leftoverVerts,postVerts,List.append_assoc] using
        rotateWithin.trans (by simpa only [List.append_assoc] using moves.append_left preVerts))
  have bound := (packedSpliceFact% Erdos556External.BipartitePackedSplices.no_growth)
    best pre (mid++Q::post) (mid++remaining++post) P combined
    (place.trans ((packedSpliceFact% Erdos556External.BipartitePackedSplices.packing_reassoc) pre P mid (Q::post)))
    (by
      rw [(packedSpliceFact% Erdos556External.BipartitePackedSplices.packing_reassoc) pre combined mid remaining,
        (packedSpliceFact% Erdos556External.BipartitePackedSplices.packing_reassoc) pre combined (mid++remaining) post] at equivalent
      exact equivalent)
  change Q.pairs+(P.pairs-early.val)≤P.pairs at bound
  omega

#check no_early_closing_chord
#print axioms no_early_closing_chord

end Erdos556External.BipartitePackedChord
