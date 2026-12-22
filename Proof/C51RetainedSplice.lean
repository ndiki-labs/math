module
import all Erdos556.OddWindows

/-! Christian Hissibini, private. A splice with reserves only outside
the replaced segment. Its retained indices are available to consumers
that count vertices in particular parts of the underlying graph. -/
namespace Erdos556External.C51RetainedSplice

open Erdos556.OddWindows
set_option autoImplicit false
universe u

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
    (fresh : ∀ t : Fin (s+1),0 < t.val → t.val < s → ∀ k : Fin (q+1),
      (k.val ≤ i.val ∨ j.val ≤ k.val) → Q.vertex k ≠ S.vertex t) :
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

/-- Replace a segment. A replacement interior may reuse a discarded vertex.
The original indices in the result are in the prefix or suffix that stayed. -/
theorem replace_segment {V : Type u} {edge : V → V → Prop} {q s : Nat}
    (Q : Path edge (q+1)) (S : Path edge (s+1))
    (positive : 0 < s) (i j : Fin (q+1)) (ordered : i.val < j.val)
    (first : S.vertex ⟨0,by omega⟩ = Q.vertex i)
    (last : S.vertex ⟨s,by omega⟩ = Q.vertex j)
    (fresh : ∀ t : Fin (s+1),0 < t.val → t.val < s → ∀ k : Fin (q+1),
      (k.val ≤ i.val ∨ j.val ≤ k.val) → Q.vertex k ≠ S.vertex t) :
    ∃ R : Path edge (q-j.val+i.val+s+1),
      R.vertex ⟨0,by omega⟩=Q.vertex ⟨0,by omega⟩ ∧
      R.vertex ⟨q-j.val+i.val+s,by omega⟩=Q.vertex ⟨q,by omega⟩ ∧
      ∀ t,(∃ k : Fin (q+1),(k.val≤i.val ∨ j.val≤k.val) ∧ R.vertex t=Q.vertex k) ∨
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
    · exact Or.inl ⟨⟨t.val,by have := i.isLt;omega⟩,Or.inl before,
        by simp only [vertex,dite_eq_left before]⟩
    · by_cases middle : t.val < i.val+s
      · exact Or.inr ⟨⟨t.val-i.val,by omega⟩,
          by change 0 < t.val-i.val;omega,
          by change t.val-i.val < s;omega,
          by simp only [vertex,dite_eq_right before,dite_eq_left middle]⟩
      · exact Or.inl ⟨⟨t.val+j.val-i.val-s,by have := j.isLt;omega⟩,
          Or.inr (by change j.val≤t.val+j.val-i.val-s;omega),
          by simp only [vertex,dite_eq_right before,dite_eq_right middle]⟩

#print axioms replace_segment

end Erdos556External.C51RetainedSplice
