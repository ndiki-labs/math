module
import all Erdos556External.ActualOddBase

/-! Private necessary cycle consumer, Christian Hissibini. Reuse the actual
generic C9 path/cycle constructors at their checked types. Label transport
is a bijection of the full graph, not a restriction to witness vertices.
-/
namespace Erdos556External.BicycleCyclePair
open Erdos556.OddWindows Erdos556External.GraphBicycles
open Erdos556External.ActualOddBase
open scoped Classical
universe u
set_option autoImplicit false

noncomputable def labelledPath {V:Type u} [Fintype V] {p:Nat}
    (G:SimpleGraph V) (P:Path G.Adj (p+1)):
    (labelled G).SimplePath p
      ((Fintype.equivFin V) (P.vertex ⟨0,by omega⟩))
      ((Fintype.equivFin V) (P.vertex ⟨p,by omega⟩)) where
  vertex i:=(Fintype.equivFin V) (P.vertex i)
  injective:=(Fintype.equivFin V).injective.comp P.injective
  first:=rfl
  last:=rfl
  consecutive:=by
    intro i
    change G.Adj ((Fintype.equivFin V).symm ((Fintype.equivFin V) (P.vertex i.castSucc)))
      ((Fintype.equivFin V).symm ((Fintype.equivFin V) (P.vertex i.succ)))
    simp only [Equiv.symm_apply_apply]
    have first:i.castSucc=(⟨i.val,by omega⟩:Fin (p+1)):=Fin.ext rfl
    have last:i.succ=(⟨i.val+1,by omega⟩:Fin (p+1)):=Fin.ext rfl
    rw [first,last]
    exact P.step ⟨i.val,by omega⟩

/-- A genuine bicycle provides both its length and the preceding cycle.
The base-closing edge and every standard-path freshness condition are used.
-/
theorem cycles {V:Type u} [Fintype V] {G:SimpleGraph V} {t p:Nat}
    (T:OddBase G t) (B:Bicycle T p):
    (labelled G).HasCycleLength (p+t) ∧ (labelled G).HasCycleLength (p+t+1) := by
  classical
  let e:=Fintype.equivFin V
  let H:=labelled G
  let base:=labelledPath G T.path
  let C:=base.vertex
  have injective:Function.Injective C:=base.injective
  have close:H.Adj (e (T.path.vertex ⟨2*t,by omega⟩))
      (e (T.path.vertex ⟨0,by omega⟩)) := by
    change G.Adj (e.symm (e (T.path.vertex ⟨2*t,by omega⟩)))
      (e.symm (e (T.path.vertex ⟨0,by omega⟩)))
    simpa only [Equiv.symm_apply_apply] using T.close
  have rim:∀i,H.Adj (C i) (C (RamseyC9.cycleStep i 1)):=
    H.cycle_embedding_of_closed_path base close
  let u:=C (0:Fin (2*t+1))
  let v:=C ⟨t,by omega⟩
  let S:H.SimplePath p u v:=
    (labelledPath G B.standard).reframe (congrArg e B.first) (congrArg e B.last)
  have shortEnd:RamseyC9.cycleStep (0:Fin (2*t+1)) t=⟨t,by omega⟩ := by
    apply Fin.ext
    change (0+t)%(2*t+1)=t
    simp only [Nat.zero_add]
    exact Nat.mod_eq_of_lt (by omega)
  have longEnd:RamseyC9.cycleStep (⟨t,by omega⟩:Fin (2*t+1)) (t+1)=0 := by
    apply Fin.ext
    change (t+(t+1))%(2*t+1)=0
    rw [show t+(t+1)=2*t+1 by omega,Nat.mod_self]
  let short:H.SimplePath t v u:=
    ((H.path_along_cycle C injective rim (0:Fin (2*t+1))
      (l:=t) (by omega)).reverse).reframe (congrArg C shortEnd) rfl
  let long:H.SimplePath (t+1) v u:=
    (H.path_along_cycle C injective rim (⟨t,by omega⟩:Fin (2*t+1))
      (l:=t+1) (by have h:=T.positive;omega)).reframe rfl (congrArg C longEnd)
  have fromArc (length:Nat) (arc:H.SimplePath length v u) (positive:0 < length)
      (along:∀j,∃r:Fin (2*t+1),arc.vertex j=C r):
      H.HasCycleLength (p+length) := by
    apply H.cycle_of_two_paths S arc (by have h:=B.long;omega) positive
    intro i j beforeI beforeJ same
    obtain ⟨r,onBase⟩:=along j
    have physical:B.standard.vertex i=T.path.vertex r := by
      apply e.injective
      exact same.trans onBase
    rcases B.clean i r physical with zero|middle
    · have index:r=(0:Fin (2*t+1)):=Fin.ext zero
      have atEnd:arc.vertex j=u:=onBase.trans (congrArg C index)
      have indices:=congrArg Fin.val (arc.injective (atEnd.trans arc.last.symm))
      change j.val=length at indices
      omega
    · have index:r=(⟨t,by omega⟩:Fin (2*t+1)):=Fin.ext middle
      have atEnd:S.vertex i=v := by
        change e (B.standard.vertex i)=e (T.path.vertex ⟨t,by omega⟩)
        exact congrArg e (physical.trans (congrArg T.path.vertex index))
      have indices:=congrArg Fin.val (S.injective (atEnd.trans S.last.symm))
      change i.val=p at indices
      omega
  constructor
  · exact fromArc t short (by have h:=T.positive;omega)
      (fun j=>⟨RamseyC9.cycleStep (0:Fin (2*t+1)) j.rev.val,rfl⟩)
  · simpa only [Nat.add_assoc] using fromArc (t+1) long (by omega)
      (fun j=>⟨RamseyC9.cycleStep (⟨t,by omega⟩:Fin (2*t+1)) j.val,rfl⟩)

#check RamseyC9.Graph.cycle_of_two_paths
#print axioms RamseyC9.Graph.cycle_of_two_paths
#check RamseyC9.Graph.path_along_cycle
#print axioms RamseyC9.Graph.path_along_cycle
#check RamseyC9.Graph.cycle_embedding_of_closed_path
#print axioms RamseyC9.Graph.cycle_embedding_of_closed_path
#check cycles
#print axioms cycles
end Erdos556External.BicycleCyclePair
