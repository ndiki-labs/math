module
public meta import Lean.PrivateName
import all Erdos556External.BipartitePackedSplices
import Lean

/-! Christian Hissibini. A residual vertex with a packed terminal
contact cannot also contact a later packed path on the other side.
The replacement loses exactly one old vertex and adds the residual one. -/
namespace Erdos556External.BipartitePackingFreshSplice

open SimpleGraph Erdos556.OddWindows BipartiteMaximumPathPacking
open BipartitePackingResidue BipartitePackedSplices
set_option autoImplicit false
universe u

macro "freshSpliceFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.BipartitePackedSplices name.getId))

def replaceFirst {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) (x : V) (phase : side x=false) (fresh : x∉P.support)
    (atOne : G.Adj x (P.path.vertex ⟨1,by have := P.positive;omega⟩)) : PairedPath G side where
  pairs := P.pairs
  positive := P.positive
  path :=
    { vertex := fun i => if i.val=0 then x else P.path.vertex i
      injective := by
        intro i j same
        by_cases i₀ : i.val=0
        · by_cases j₀ : j.val=0
          · exact Fin.ext (by omega)
          · simp only [if_pos i₀,if_neg j₀] at same
            exact False.elim (fresh (List.mem_ofFn.2 ⟨j,same.symm⟩))
        by_cases j₀ : j.val=0
        · simp only [if_neg i₀,if_pos j₀] at same
          exact False.elim (fresh (List.mem_ofFn.2 ⟨i,same⟩))
        simp only [if_neg i₀,if_neg j₀] at same
        exact P.path.injective same
      step := by
        intro t
        by_cases zero : t.val=0
        · simpa [zero] using atOne
        · simpa [zero] using P.path.step t }
  phase := by
    intro i
    by_cases zero : i.val=0
    · simpa [zero] using phase
    · simpa [zero] using P.phase i

theorem replaced_support {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) (x : V) (phase : side x=false) (fresh : x∉P.support)
    (atOne : G.Adj x (P.path.vertex ⟨1,by have := P.positive;omega⟩)) :
    (replaceFirst P x phase fresh atOne).support=x::P.support.drop 1 := by
  apply List.ext_getElem
  · have positive := P.positive
    simp only [replaceFirst,PairedPath.support,List.length_ofFn,List.length_cons,List.length_drop]
    omega
  · intro i left right
    cases i with
    | zero => simp [PairedPath.support,replaceFirst]
    | succ i =>
      simp only [PairedPath.support,List.getElem_ofFn,List.getElem_cons_succ,List.getElem_drop,
        replaceFirst,Nat.succ_ne_zero,if_false,Nat.add_comm]

/-- GRS (C) in the orientation needed by the least-index argument. -/
theorem no_residual_contact_later {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (best : Best G side) (pre mid post : List (PairedPath G side)) (P Q : PairedPath G side)
    (place : best.current.paths=pre++P::mid++Q::post)
    (x : V) (X : side x=false) (fresh : x∉supports best.current.paths)
    (enter : G.Adj (last P) x) (j : Fin Q.pairs) :
    ¬G.Adj x (Q.path.vertex ⟨2*j.val+1,by have := j.isLt;omega⟩) := by
  intro exit
  have jLt := j.isLt
  let beforeSlice := chunk Q 0 j.val (by omega)
  let suffix := slice Q j.val (Q.pairs-j.val) (by omega) (by omega)
  let removed := Q.path.vertex ⟨2*j.val,by omega⟩
  let kept := Q.support.drop (2*j.val+1)
  have freshP : x∉P.support := fun h => fresh (List.mem_flatMap.2 ⟨P,by simp [place],h⟩)
  have freshQ : x∉Q.support := fun h => fresh (List.mem_flatMap.2 ⟨Q,by simp [place],h⟩)
  have freshTail : x∉suffix.support := by
    intro occurs
    obtain ⟨i,whereX⟩ := List.mem_ofFn.1 occurs
    have fits := i.isLt
    change i.val<2*(Q.pairs-j.val) at fits
    exact freshQ (List.mem_ofFn.2 ⟨⟨2*j.val+i.val,by omega⟩,whereX⟩)
  have onward : G.Adj x (suffix.path.vertex ⟨1,by have := suffix.positive;omega⟩) :=
    exit
  let R := replaceFirst suffix x X freshTail onward
  have starts : first R=x := by simp [first,R,replaceFirst]
  have link : G.Adj (last P) (first R) := by rw [starts];exact enter
  have apart : ∀ a b,P.path.vertex a≠R.path.vertex b := by
    intro a b same
    by_cases firstSlot : b.val=0
    · have hit : P.path.vertex a=x := by simpa [R,replaceFirst,firstSlot] using same
      exact freshP (List.mem_ofFn.2 ⟨a,hit⟩)
    have wide : b.val<2*(Q.pairs-j.val) := b.isLt
    have hit : P.path.vertex a=Q.path.vertex ⟨2*j.val+b.val,by omega⟩ := by
      simpa [R,replaceFirst,firstSlot,suffix,slice] using same
    exact (freshSpliceFact% Erdos556External.BipartitePackedSplices.original_apart)
      best pre mid post P Q place a _ hit
  let combined := join P R apart link
  have suffixForm : suffix.support=Q.support.drop (2*j.val) := by
    rw [slice_support]
    apply List.take_of_length_le
    simp only [PairedPath.support,List.length_drop,List.length_ofFn]
    omega
  have supportR : R.support=x::kept := by
    rw [replaced_support,suffixForm,List.drop_drop]
  have supportCombined : combined.support=P.support++x::kept := by
    rw [join_support,supportR]
  have preForm : supports beforeSlice=Q.support.take (2*j.val) := by
    simpa only [Nat.mul_zero,List.drop_zero] using chunk_support Q 0 j.val (by omega)
  have cutOrder : Q.support=supports beforeSlice++removed::kept := by
    rw [preForm]
    have len : 2*j.val<Q.support.length := by simp only [PairedPath.support,List.length_ofFn];omega
    have form := (List.take_append_drop (2*j.val) Q.support).symm
    rw [List.drop_eq_getElem_cons len] at form
    have atSlot : Q.support[2*j.val]=removed := List.getElem_ofFn (f := Q.path.vertex) len
    rw [atSlot] at form
    exact form
  let a := supports pre++P.support
  let b := supports mid++supports beforeSlice
  let d := supports post
  let shared := a++b++kept++d
  have before : (supports best.current.paths).Perm (removed::shared) := by
    rw [place]
    simp only [supports,List.flatMap_append,List.flatMap_cons] at *
    rw [cutOrder]
    have move : ((a++b)++removed::(kept++d)).Perm (removed::((a++b)++(kept++d))) :=
      List.perm_middle
    simpa only [a,b,d,shared,supports,List.append_assoc,List.cons_append] using move
  have after : (supports (pre++combined::mid++beforeSlice++post)).Perm (x::shared) := by
    simp only [supports,List.flatMap_append,List.flatMap_cons]
    rw [supportCombined]
    have slide : (kept++b).Perm (b++kept) := List.perm_append_comm
    have move : (a++x::(b++kept++d)).Perm (x::(a++(b++kept++d))) := List.perm_middle
    have rotate := ((slide.append_right d).cons x).append_left a
    have complete : (a++x::(kept++b++d)).Perm (x::shared) := by
      have both := rotate.trans (by simpa only [shared,List.append_assoc] using move)
      simpa only [shared,List.append_assoc] using both
    simpa only [a,b,d,supports,List.append_assoc,List.cons_append] using complete
  have sharedND := (List.nodup_cons.1 (before.nodup_iff.1 best.current.disjoint)).2
  have sharedFresh : x∉shared := fun h => fresh (before.mem_iff.2 (List.mem_cons_of_mem removed h))
  let packed : Packing G side :=
    ⟨pre++combined::mid++beforeSlice++post,after.nodup_iff.2 (List.nodup_cons.2 ⟨sharedFresh,sharedND⟩)⟩
  have lengthsBefore := before.length_eq
  have lengthsAfter := after.length_eq
  change (supports packed.paths).length=(x::shared).length at lengthsAfter
  rw [best.current.support_length,List.length_cons] at lengthsBefore
  rw [packed.support_length,List.length_cons] at lengthsAfter
  have tie : packed.total=best.current.total := by omega
  have earlier : best.current.sizes=pre.map PairedPath.pairs++P.pairs::(mid++Q::post).map PairedPath.pairs := by
    simp [Packing.sizes,place,List.append_assoc]
  have later : packed.sizes=pre.map PairedPath.pairs++combined.pairs::(mid++beforeSlice++post).map PairedPath.pairs := by
    simp [Packing.sizes,packed,List.append_assoc]
  have impossible := best.first_change packed _ _ _ _ _ tie earlier later
  change P.pairs+(Q.pairs-j.val)≤P.pairs at impossible
  omega

#check no_residual_contact_later
#print axioms no_residual_contact_later

end Erdos556External.BipartitePackingFreshSplice
