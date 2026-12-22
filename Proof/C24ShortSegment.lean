module
import all ShortExteriorSplice

/-! A splice may reuse vertices of the replaced segment. Its interior avoids
the retained prefix and suffix. -/
namespace Erdos556External.C24ShortSegment
open Erdos556.OddWindows
universe u
set_option autoImplicit false

private def vertex {V : Type u} {edge : V → V → Prop} {q s : Nat}
    (Q : Path edge (q+1)) (S : Path edge (s+1))
    (positive : 0 < s) (i j : Fin (q+1)) (ordered : i.val < j.val)
    (t : Fin (q-j.val+i.val+s+1)) : V :=
  if before : t.val ≤ i.val then Q.vertex ⟨t.val,by have := i.isLt;omega⟩
  else if middle : t.val < i.val+s then S.vertex ⟨t.val-i.val,by omega⟩
  else Q.vertex ⟨t.val+j.val-i.val-s,by have := j.isLt;omega⟩

private theorem vertex_middle {V : Type u} {edge : V → V → Prop} {q s : Nat}
    (Q : Path edge (q+1)) (S : Path edge (s+1))
    (positive : 0 < s) (i j : Fin (q+1)) (ordered : i.val < j.val)
    (first : S.vertex ⟨0,by omega⟩ = Q.vertex i)
    (last : S.vertex ⟨s,by omega⟩ = Q.vertex j)
    (t : Fin (q-j.val+i.val+s+1))
    (lower : i.val ≤ t.val) (upper : t.val ≤ i.val+s) :
    vertex Q S positive i j ordered t = S.vertex ⟨t.val-i.val,by omega⟩ := by
  by_cases before : t.val ≤ i.val
  · have atFirst : t.val=i.val := by omega
    have pIndex : (⟨t.val,by have := i.isLt;omega⟩ : Fin (q+1))=i := Fin.ext atFirst
    simp only [vertex,dite_eq_left before,pIndex,show t.val-i.val=0 by omega]
    exact first.symm
  · by_cases middle : t.val < i.val+s
    · simp only [vertex,dite_eq_right before,dite_eq_left middle]
    · have pIndex : t.val+j.val-i.val-s=j.val := by omega
      simp only [vertex,dite_eq_right before,dite_eq_right middle,pIndex,
        show t.val-i.val=s by omega]
      exact last.symm

/-- Interior disjointness is a physical premise, not a numerical budget.
The resulting path has exactly q-(j-i)+s edges. -/
private def splice {V : Type u} {edge : V → V → Prop} {q s : Nat}
    (Q : Path edge (q+1)) (S : Path edge (s+1))
    (positive : 0 < s) (i j : Fin (q+1)) (ordered : i.val < j.val)
    (first : S.vertex ⟨0,by omega⟩ = Q.vertex i)
    (last : S.vertex ⟨s,by omega⟩ = Q.vertex j)
    (fresh : ∀ t : Fin (s+1),0 < t.val → t.val < s → ∀ k : Fin (q+1),k.val ≤ i.val ∨ j.val ≤ k.val → Q.vertex k ≠ S.vertex t) :
    Path edge (q-j.val+i.val+s+1) where
  vertex := vertex Q S positive i j ordered
  injective := by
    intro t r same
    have ii := i.isLt
    have ji := j.isLt
    by_cases tb : t.val ≤ i.val
    · by_cases rb : r.val ≤ i.val
      · simp only [vertex,dite_eq_left tb,dite_eq_left rb] at same
        have indices := congrArg (fun k : Fin (q+1) => k.val) (Q.injective same)
        change t.val=r.val at indices
        exact Fin.ext indices
      · by_cases rm : r.val < i.val+s
        · simp only [vertex,dite_eq_left tb,dite_eq_right rb,dite_eq_left rm] at same
          exact False.elim (fresh ⟨r.val-i.val,by omega⟩
            (by change 0 < r.val-i.val;omega) (by change r.val-i.val < s;omega)
            ⟨t.val,by omega⟩ (Or.inl tb) same)
        · simp only [vertex,dite_eq_left tb,dite_eq_right rb,dite_eq_right rm] at same
          have indices := congrArg (fun k : Fin (q+1) => k.val) (Q.injective same)
          change t.val=r.val+j.val-i.val-s at indices
          exact False.elim (by omega)
    · by_cases tm : t.val < i.val+s
      · by_cases rb : r.val ≤ i.val
        · simp only [vertex,dite_eq_right tb,dite_eq_left tm,dite_eq_left rb] at same
          exact False.elim (fresh ⟨t.val-i.val,by omega⟩
            (by change 0 < t.val-i.val;omega) (by change t.val-i.val < s;omega)
            ⟨r.val,by omega⟩ (Or.inl rb) same.symm)
        · by_cases rm : r.val < i.val+s
          · simp only [vertex,dite_eq_right tb,dite_eq_left tm,dite_eq_right rb,dite_eq_left rm] at same
            have indices := congrArg (fun k : Fin (s+1) => k.val) (S.injective same)
            change t.val-i.val=r.val-i.val at indices
            exact Fin.ext (by omega)
          · simp only [vertex,dite_eq_right tb,dite_eq_left tm,dite_eq_right rb,dite_eq_right rm] at same
            exact False.elim (fresh ⟨t.val-i.val,by omega⟩
              (by change 0 < t.val-i.val;omega) (by change t.val-i.val < s;omega)
              ⟨r.val+j.val-i.val-s,by omega⟩ (Or.inr (by change j.val≤r.val+j.val-i.val-s;omega)) same.symm)
      · by_cases rb : r.val ≤ i.val
        · simp only [vertex,dite_eq_right tb,dite_eq_right tm,dite_eq_left rb] at same
          have indices := congrArg (fun k : Fin (q+1) => k.val) (Q.injective same)
          change t.val+j.val-i.val-s=r.val at indices
          exact False.elim (by omega)
        · by_cases rm : r.val < i.val+s
          · simp only [vertex,dite_eq_right tb,dite_eq_right tm,dite_eq_right rb,dite_eq_left rm] at same
            exact False.elim (fresh ⟨r.val-i.val,by omega⟩
              (by change 0 < r.val-i.val;omega) (by change r.val-i.val < s;omega)
              ⟨t.val+j.val-i.val-s,by omega⟩ (Or.inr (by change j.val≤t.val+j.val-i.val-s;omega)) same)
          · simp only [vertex,dite_eq_right tb,dite_eq_right tm,dite_eq_right rb,dite_eq_right rm] at same
            have indices := congrArg (fun k : Fin (q+1) => k.val) (Q.injective same)
            change t.val+j.val-i.val-s=r.val+j.val-i.val-s at indices
            exact Fin.ext (by omega)
  step := by
    intro t
    have ti := t.isLt
    have ji := j.isLt
    by_cases before : t.val < i.val
    · have actual := Q.step ⟨t.val,by omega⟩
      simpa only [vertex,dite_eq_left (show t.val ≤ i.val by omega),
        dite_eq_left (show t.val+1 ≤ i.val by omega)] using actual
    · by_cases middle : t.val < i.val+s
      · have actual := S.step ⟨t.val-i.val,by omega⟩
        change edge (vertex Q S positive i j ordered ⟨t.val,by omega⟩)
          (vertex Q S positive i j ordered ⟨t.val+1,by omega⟩)
        rw [vertex_middle Q S positive i j ordered first last _
          (by change i.val ≤ t.val;omega) (by change t.val ≤ i.val+s;omega),
          vertex_middle Q S positive i j ordered first last _
          (by change i.val ≤ t.val+1;omega) (by change t.val+1 ≤ i.val+s;omega)]
        simpa only [show t.val+1-i.val=(t.val-i.val)+1 by omega] using actual
      · have actual := Q.step ⟨t.val+j.val-i.val-s,by omega⟩
        have next : t.val+1+j.val-i.val-s=(t.val+j.val-i.val-s)+1 := by omega
        simpa only [vertex,dite_eq_right (show ¬t.val ≤ i.val by omega),dite_eq_right middle,
          dite_eq_right (show ¬t.val+1 ≤ i.val by omega),
          dite_eq_right (show ¬t.val+1 < i.val+s by omega),next] using actual

/-- A true replacement path, prescribed ends, exact length and explicit
support. This does not assert the existence of a fresh replacement. -/
theorem replace_segment {V : Type u} {edge : V → V → Prop} {q s : Nat}
    (Q : Path edge (q+1)) (S : Path edge (s+1))
    (positive : 0 < s) (i j : Fin (q+1)) (ordered : i.val < j.val)
    (first : S.vertex ⟨0,by omega⟩ = Q.vertex i)
    (last : S.vertex ⟨s,by omega⟩ = Q.vertex j)
    (fresh : ∀ t : Fin (s+1),0 < t.val → t.val < s → ∀ k : Fin (q+1),k.val ≤ i.val ∨ j.val ≤ k.val → Q.vertex k ≠ S.vertex t) :
    ∃ R : Path edge (q-j.val+i.val+s+1),
      R.vertex ⟨0,by omega⟩=Q.vertex ⟨0,by omega⟩ ∧
      R.vertex ⟨q-j.val+i.val+s,by omega⟩=Q.vertex ⟨q,by omega⟩ ∧
      ∀ t,(∃ k,R.vertex t=Q.vertex k) ∨
        (∃ k : Fin (s+1),0 < k.val ∧ k.val < s ∧ R.vertex t=S.vertex k) := by
  have ji := j.isLt
  let R := splice Q S positive i j ordered first last fresh
  refine ⟨R,?_,?_,?_⟩
  · simp only [R,splice,vertex,dite_eq_left (show 0 ≤ i.val by omega)]
  · have before : ¬q-j.val+i.val+s ≤ i.val := by omega
    have middle : ¬q-j.val+i.val+s < i.val+s := by omega
    have finalIndex : q-j.val+i.val+s+j.val-i.val-s=q := by omega
    simp only [R,splice,vertex,dite_eq_right before,dite_eq_right middle,finalIndex]
  · intro t
    dsimp only [R,splice]
    by_cases before : t.val ≤ i.val
    · exact Or.inl ⟨⟨t.val,by have := i.isLt;omega⟩,
        by simp only [vertex,dite_eq_left before]⟩
    · by_cases middle : t.val < i.val+s
      · exact Or.inr ⟨⟨t.val-i.val,by omega⟩,
          by change 0 < t.val-i.val;omega,
          by change t.val-i.val < s;omega,
          by simp only [vertex,dite_eq_right before,dite_eq_left middle]⟩
      · exact Or.inl ⟨⟨t.val+j.val-i.val-s,by have := j.isLt;omega⟩,
          by simp only [vertex,dite_eq_right before,dite_eq_right middle]⟩


theorem extend_of_list {V : Type u} {edge : V→V→Prop} {q s upper : Nat}
    (P : Path edge (q+1)) (i j : Fin (q+1)) (xs : List V)
    (ordered : i.val < j.val) (longer : j.val < i.val+s) (bounded : i.val+s ≤ j.val+upper)
    (simple : Erdos556Splices.Simple edge xs) (len : xs.length=s+1)
    (first : xs.head?=some (P.vertex i)) (last : xs.getLast?=some (P.vertex j))
    (fresh : ∀ v∈xs,v≠P.vertex i → v≠P.vertex j → ∀ k : Fin (q+1),
      k.val ≤ i.val ∨ j.val ≤ k.val → P.vertex k≠v) :
    ShortExteriorSplice.ExtendsBy P upper := by
  let D := Erdos556.IndexedPaths.ofList xs simple len
  have firstD : D.vertex ⟨0,by omega⟩=P.vertex i :=
    Erdos556.IndexedPaths.ofList_first xs simple len (by omega) _ first
  have lastD : D.vertex ⟨s,by omega⟩=P.vertex j := by
    simpa using Erdos556.IndexedPaths.ofList_last xs simple len (by omega) _ last
  have kept (t : Fin (s+1)) (positive : 0 < t.val) (upper : t.val < s) (k : Fin (q+1))
      (outside : k.val ≤ i.val ∨ j.val ≤ k.val) : P.vertex k≠D.vertex t := by
    have notFirst : D.vertex t≠P.vertex i := by
      intro same
      have index := congrArg Fin.val (D.injective (same.trans firstD.symm))
      change t.val=0 at index
      omega
    have notLast : D.vertex t≠P.vertex j := by
      intro same
      have index := congrArg Fin.val (D.injective (same.trans lastD.symm))
      change t.val=s at index
      omega
    exact fresh (D.vertex t) (List.getElem_mem _) notFirst notLast k outside
  obtain ⟨R,hR,tR,_⟩ := replace_segment P D (by omega) i j ordered firstD lastD kept
  let d := i.val+s-j.val
  have arithmetic : q-j.val+i.val+s=q+d := by have h := j.isLt; dsimp [d]; omega
  let T : Path edge (q+d+1) :=
    ⟨fun k=>R.vertex ⟨k.val,by have h := k.isLt;omega⟩,
      fun a b same=>Fin.ext (congrArg
        (fun w : Fin (q-j.val+i.val+s+1)=>w.val) (R.injective same)),
      fun k=>R.step ⟨k.val,by have h := k.isLt;omega⟩⟩
  refine ⟨d,by dsimp [d];omega,by dsimp [d];omega,T,hR,?_⟩
  change R.vertex ⟨q+d,by omega⟩=P.vertex (Fin.last q)
  have endEq : (⟨q+d,by omega⟩ : Fin (q-j.val+i.val+s+1)) =
      ⟨q-j.val+i.val+s,by omega⟩ := Fin.ext (by exact arithmetic.symm)
  exact (congrArg R.vertex endEq).trans tR

#print axioms extend_of_list
end Erdos556External.C24ShortSegment
