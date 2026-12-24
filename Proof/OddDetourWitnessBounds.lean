module
import all Erdos556External.ExactLongDetours

namespace Erdos556External.OddDetourWitnessBounds
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
set_option autoImplicit false
universe u

set_option maxHeartbeats 1200000 in
theorem two_vertices {V : Type u} {edge : V → V → Prop} {q : Nat}
    (T : Path edge (q+1)) (x y : V) (different : x≠y)
    (freshX : ∀ k,T.vertex k≠x) (freshY : ∀ k,T.vertex k≠y)
    (i j : Fin (q+1)) (gap : i.val+2=j.val)
    (first : edge (T.vertex i) x) (between : edge x y) (last : edge y (T.vertex j)) :
    Extends T := by
  have neq : T.vertex i≠T.vertex j := by
    intro same
    have sameIndex := congrArg Fin.val (T.injective same)
    omega
  let D : Path edge 4 := Erdos556.IndexedPaths.ofList [T.vertex i,x,y,T.vertex j]
    ⟨by simp [List.nodup_cons,freshX,freshY,different,neq,
        fun k => Ne.symm (freshX k),fun k=>Ne.symm (freshY k)],
      Erdos556Splices.Chain.cons first
      (Erdos556Splices.Chain.cons between
        (Erdos556Splices.Chain.cons last (Erdos556Splices.Chain.single _)))⟩ rfl
  apply PathExtension.from_detour T D i j (by omega) (by omega) (by omega) rfl rfl
  intro t positive below k
  have cases : t.val=1 ∨ t.val=2 := by omega
  rcases cases with ht|ht
  · change T.vertex k≠([T.vertex i,x,y,T.vertex j] : List V)[t.val]
    simpa only [ht,List.getElem_cons_zero,List.getElem_cons_succ] using freshX k
  change T.vertex k≠([T.vertex i,x,y,T.vertex j] : List V)[t.val]
  simpa only [ht,List.getElem_cons_zero,List.getElem_cons_succ] using freshY k

theorem no_consecutive {V : Type u} {edge : V → V → Prop} {q : Nat}
    (symm : ∀ x y,edge x y → edge y x) (T : Path edge (q+1))
    (absent : ¬Extends T) (x : V) (fresh : ∀ k,T.vertex k≠x)
    {i j : Fin (q+1)} (step : i.val+1=j.val)
    (first : edge x (T.vertex i)) (last : edge x (T.vertex j)) : False := by
  apply absent
  have neq : T.vertex i≠T.vertex j := by
    intro same
    have sameIndex := congrArg Fin.val (T.injective same)
    omega
  let D : Path edge 3 := Erdos556.IndexedPaths.ofList [T.vertex i,x,T.vertex j]
    ⟨by simp [List.nodup_cons,fresh,neq,fun k=>Ne.symm (fresh k)],
      Erdos556Splices.Chain.cons (symm _ _ first)
      (Erdos556Splices.Chain.cons last (Erdos556Splices.Chain.single _))⟩ rfl
  apply PathExtension.from_detour T D i j (by omega) (by omega) (by omega) rfl rfl
  intro t positive below k
  have ht : t.val=1 := by omega
  change T.vertex k≠([T.vertex i,x,T.vertex j] : List V)[t.val]
  simpa only [ht,List.getElem_cons_zero,List.getElem_cons_succ] using fresh k

theorem contacts_at_odd_anchor {V : Type u} {edge : V → V → Prop} {q : Nat}
    (symm : ∀ x y,edge x y → edge y x) (T : Path edge (q+1))
    (absent : ¬Extends T) (x : V) (fresh : ∀ k,T.vertex k≠x)
    (even : q%2=0) (k : Fin (q+1)) (odd : k.val%2=1) (anchor : edge x (T.vertex k)) :
    contacts T x≤q/2 := by
  classical
  let send (i : {i // edge x (T.vertex i)}) : Fin (q/2) :=
    ⟨if i.val.val≤k.val then i.val.val/2 else (i.val.val-1)/2,by
      have hi:=i.val.isLt
      have hk:=k.isLt
      split <;> omega⟩
  have once : Function.Injective send := by
    rintro ⟨i,hi⟩ ⟨j,hj⟩ same
    apply Subtype.ext
    apply Fin.ext
    have eq := congrArg Fin.val same
    change (if i.val≤k.val then i.val/2 else (i.val-1)/2) =
      (if j.val≤k.val then j.val/2 else (j.val-1)/2) at eq
    split at eq <;> split at eq <;> rename_i a b
    · rcases (show i.val=j.val ∨ i.val+1=j.val ∨ j.val+1=i.val by omega) with h|h|h
      · exact h
      · exact False.elim (no_consecutive symm T absent x fresh h hi hj)
      exact False.elim (no_consecutive symm T absent x fresh h hj hi)
    · have step : k.val+1=j.val := by omega
      exact False.elim (no_consecutive symm T absent x fresh step anchor hj)
    · have step : k.val+1=i.val := by omega
      exact False.elim (no_consecutive symm T absent x fresh step anchor hi)
    rcases (show i.val=j.val ∨ i.val+1=j.val ∨ j.val+1=i.val by omega) with h|h|h
    · exact h
    · exact False.elim (no_consecutive symm T absent x fresh h hi hj)
    exact False.elim (no_consecutive symm T absent x fresh h hj hi)
  simpa only [contacts,Fintype.card_fin] using Fintype.card_le_of_injective send once

#print axioms two_vertices
#print axioms contacts_at_odd_anchor
end Erdos556External.OddDetourWitnessBounds
