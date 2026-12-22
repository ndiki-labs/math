module
import all Erdos556.OddWindows

/-! Private candidate, Christian Hissibini. NOT YET KERNEL CHECKED.
Selected consumer: the proposed short-path bound in
BFG-SHORT-DOMAIN-SELECTION-PLAN-R2.md, variant of the use of BFG4.9.
Replace a literal segment of a simple path by an actual simple path.
The replacement interiors must avoid ALL vertices of the original path.
This constructs a splice from supplied paths; recruitment remains separate.
Lengths below count edges, while OddWindows.Path counts vertices.
-/
namespace Erdos556External.PathSegmentSplice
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
    simp only [vertex,dif_pos before,pIndex,show t.val-i.val=0 by omega]
    exact first.symm
  · by_cases middle : t.val < i.val+s
    · simp only [vertex,dif_neg before,dif_pos middle]
    · have pIndex : t.val+j.val-i.val-s=j.val := by omega
      simp only [vertex,dif_neg before,dif_neg middle,pIndex,
        show t.val-i.val=s by omega]
      exact last.symm

/-- Interior disjointness is a physical premise, not a numerical budget.
The resulting path has exactly q-(j-i)+s edges. -/
private def splice {V : Type u} {edge : V → V → Prop} {q s : Nat}
    (Q : Path edge (q+1)) (S : Path edge (s+1))
    (positive : 0 < s) (i j : Fin (q+1)) (ordered : i.val < j.val)
    (first : S.vertex ⟨0,by omega⟩ = Q.vertex i)
    (last : S.vertex ⟨s,by omega⟩ = Q.vertex j)
    (fresh : ∀ t : Fin (s+1),0 < t.val → t.val < s → ∀ k,Q.vertex k ≠ S.vertex t) :
    Path edge (q-j.val+i.val+s+1) where
  vertex := vertex Q S positive i j ordered
  injective := by
    intro t r same
    have ii := i.isLt
    have ji := j.isLt
    by_cases tb : t.val ≤ i.val
    · by_cases rb : r.val ≤ i.val
      · simp only [vertex,dif_pos tb,dif_pos rb] at same
        have indices := congrArg (fun k : Fin (q+1) => k.val) (Q.injective same)
        change t.val=r.val at indices
        exact Fin.ext indices
      · by_cases rm : r.val < i.val+s
        · simp only [vertex,dif_pos tb,dif_neg rb,dif_pos rm] at same
          exact False.elim (fresh ⟨r.val-i.val,by omega⟩
            (by change 0 < r.val-i.val;omega) (by change r.val-i.val < s;omega)
            ⟨t.val,by omega⟩ same)
        · simp only [vertex,dif_pos tb,dif_neg rb,dif_neg rm] at same
          have indices := congrArg (fun k : Fin (q+1) => k.val) (Q.injective same)
          change t.val=r.val+j.val-i.val-s at indices
          exact False.elim (by omega)
    · by_cases tm : t.val < i.val+s
      · by_cases rb : r.val ≤ i.val
        · simp only [vertex,dif_neg tb,dif_pos tm,dif_pos rb] at same
          exact False.elim (fresh ⟨t.val-i.val,by omega⟩
            (by change 0 < t.val-i.val;omega) (by change t.val-i.val < s;omega)
            ⟨r.val,by omega⟩ same.symm)
        · by_cases rm : r.val < i.val+s
          · simp only [vertex,dif_neg tb,dif_pos tm,dif_neg rb,dif_pos rm] at same
            have indices := congrArg (fun k : Fin (s+1) => k.val) (S.injective same)
            change t.val-i.val=r.val-i.val at indices
            exact Fin.ext (by omega)
          · simp only [vertex,dif_neg tb,dif_pos tm,dif_neg rb,dif_neg rm] at same
            exact False.elim (fresh ⟨t.val-i.val,by omega⟩
              (by change 0 < t.val-i.val;omega) (by change t.val-i.val < s;omega)
              ⟨r.val+j.val-i.val-s,by omega⟩ same.symm)
      · by_cases rb : r.val ≤ i.val
        · simp only [vertex,dif_neg tb,dif_neg tm,dif_pos rb] at same
          have indices := congrArg (fun k : Fin (q+1) => k.val) (Q.injective same)
          change t.val+j.val-i.val-s=r.val at indices
          exact False.elim (by omega)
        · by_cases rm : r.val < i.val+s
          · simp only [vertex,dif_neg tb,dif_neg tm,dif_neg rb,dif_pos rm] at same
            exact False.elim (fresh ⟨r.val-i.val,by omega⟩
              (by change 0 < r.val-i.val;omega) (by change r.val-i.val < s;omega)
              ⟨t.val+j.val-i.val-s,by omega⟩ same)
          · simp only [vertex,dif_neg tb,dif_neg tm,dif_neg rb,dif_neg rm] at same
            have indices := congrArg (fun k : Fin (q+1) => k.val) (Q.injective same)
            change t.val+j.val-i.val-s=r.val+j.val-i.val-s at indices
            exact Fin.ext (by omega)
  step := by
    intro t
    have ti := t.isLt
    have ji := j.isLt
    by_cases before : t.val < i.val
    · have actual := Q.step ⟨t.val,by omega⟩
      simpa only [vertex,dif_pos (show t.val ≤ i.val by omega),
        dif_pos (show t.val+1 ≤ i.val by omega)] using actual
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
        simpa only [vertex,dif_neg (show ¬t.val ≤ i.val by omega),dif_neg middle,
          dif_neg (show ¬t.val+1 ≤ i.val by omega),
          dif_neg (show ¬t.val+1 < i.val+s by omega),next] using actual

/-- A true replacement path, prescribed ends, exact length and explicit
support. This does not assert the existence of a fresh replacement. -/
theorem replace_segment {V : Type u} {edge : V → V → Prop} {q s : Nat}
    (Q : Path edge (q+1)) (S : Path edge (s+1))
    (positive : 0 < s) (i j : Fin (q+1)) (ordered : i.val < j.val)
    (first : S.vertex ⟨0,by omega⟩ = Q.vertex i)
    (last : S.vertex ⟨s,by omega⟩ = Q.vertex j)
    (fresh : ∀ t : Fin (s+1),0 < t.val → t.val < s → ∀ k,Q.vertex k ≠ S.vertex t) :
    ∃ R : Path edge (q-j.val+i.val+s+1),
      R.vertex ⟨0,by omega⟩=Q.vertex ⟨0,by omega⟩ ∧
      R.vertex ⟨q-j.val+i.val+s,by omega⟩=Q.vertex ⟨q,by omega⟩ ∧
      ∀ t,(∃ k,R.vertex t=Q.vertex k) ∨
        (∃ k : Fin (s+1),0 < k.val ∧ k.val < s ∧ R.vertex t=S.vertex k) := by
  have ji := j.isLt
  let R := splice Q S positive i j ordered first last fresh
  refine ⟨R,?_,?_,?_⟩
  · simp only [R,splice,vertex,dif_pos (show 0 ≤ i.val by omega)]
  · have before : ¬q-j.val+i.val+s ≤ i.val := by omega
    have middle : ¬q-j.val+i.val+s < i.val+s := by omega
    have finalIndex : q-j.val+i.val+s+j.val-i.val-s=q := by omega
    simp only [R,splice,vertex,dif_neg before,dif_neg middle,finalIndex]
  · intro t
    dsimp only [R,splice]
    by_cases before : t.val ≤ i.val
    · exact Or.inl ⟨⟨t.val,by have := i.isLt;omega⟩,
        by simp only [vertex,dif_pos before]⟩
    · by_cases middle : t.val < i.val+s
      · exact Or.inr ⟨⟨t.val-i.val,by omega⟩,
          by change 0 < t.val-i.val;omega,
          by change t.val-i.val < s;omega,
          by simp only [vertex,dif_neg before,dif_pos middle]⟩
      · exact Or.inl ⟨⟨t.val+j.val-i.val-s,by have := j.isLt;omega⟩,
          by simp only [vertex,dif_neg before,dif_neg middle]⟩

/-- A middle chord produces an actual shorter path, still with at least
three edges. Its vertices all belong to the original path. -/
theorem chord_shortcut {V : Type u} {edge : V → V → Prop} {q : Nat}
    (Q : Path edge (q+1)) (i j : Fin (q+1))
    (gap : i.val+2 ≤ j.val) (room : j.val+2 ≤ q+i.val)
    (chord : edge (Q.vertex i) (Q.vertex j)) :
    ∃ r, r=q-j.val+i.val+1 ∧ 3 ≤ r ∧ r < q ∧
      ∃ R : Path edge (r+1),
        R.vertex ⟨0,by omega⟩=Q.vertex ⟨0,by omega⟩ ∧
        R.vertex ⟨r,by omega⟩=Q.vertex ⟨q,by omega⟩ ∧
        ∀ t,∃ k,R.vertex t=Q.vertex k := by
  have ends : Q.vertex i ≠ Q.vertex j := by
    intro same
    have values := congrArg Fin.val (Q.injective same)
    omega
  let S : Path edge 2 := {
    vertex := fun t => if t.val=0 then Q.vertex i else Q.vertex j
    injective := by
      intro a b same
      have ai := a.isLt
      have bi := b.isLt
      by_cases az : a.val=0
      · by_cases bz : b.val=0
        · exact Fin.ext (by omega)
        · simp only [ite_eq_left az,ite_eq_right bz] at same
          exact False.elim (ends same)
      · by_cases bz : b.val=0
        · simp only [ite_eq_right az,ite_eq_left bz] at same
          exact False.elim (ends same.symm)
        · exact Fin.ext (by omega)
    step := by
      intro t
      have zero : t.val=0 := by have := t.isLt;omega
      simpa only [ite_eq_left zero,ite_eq_right (show t.val+1 ≠ 0 by omega)] using chord }
  obtain ⟨R,first,last,inside⟩ := replace_segment Q S (by decide) i j (by omega)
    (by simp [S]) (by simp [S]) (by intro t lower upper;omega)
  have ji := j.isLt
  refine ⟨q-j.val+i.val+1,rfl,by omega,by omega,R,first,last,?_⟩
  intro t
  rcases inside t with old | ⟨k,lower,upper,_⟩
  · exact old
  · omega

/-- A two-edge detour uses a vertex fresh from ALL of Q. When the removed
segment has at least three edges, this constructs a strictly shorter simple
path. The explicit room condition keeps its length at least three. -/
theorem fresh_shortcut {V : Type u} {edge : V → V → Prop} {q : Nat}
    (Q : Path edge (q+1)) (i j : Fin (q+1))
    (gap : i.val+3 ≤ j.val) (room : j.val+1 ≤ q+i.val)
    (z : V) (fresh : ∀ k,Q.vertex k ≠ z)
    (enter : edge (Q.vertex i) z) (exit : edge z (Q.vertex j)) :
    ∃ r, r=q-j.val+i.val+2 ∧ 3 ≤ r ∧ r < q ∧
      ∃ R : Path edge (r+1),
        R.vertex ⟨0,by omega⟩=Q.vertex ⟨0,by omega⟩ ∧
        R.vertex ⟨r,by omega⟩=Q.vertex ⟨q,by omega⟩ ∧
        ∀ t,(∃ k,R.vertex t=Q.vertex k) ∨ R.vertex t=z := by
  have ends : Q.vertex i ≠ Q.vertex j := by
    intro same
    have values := congrArg Fin.val (Q.injective same)
    omega
  let S : Path edge 3 := {
    vertex := fun t => if t.val=0 then Q.vertex i else if t.val=1 then z else Q.vertex j
    injective := by
      intro a b same
      have ai := a.isLt
      have bi := b.isLt
      by_cases az : a.val=0
      · by_cases bz : b.val=0
        · exact Fin.ext (by omega)
        · by_cases bo : b.val=1
          · simp only [ite_eq_left az,ite_eq_right bz,ite_eq_left bo] at same
            exact False.elim (fresh i same)
          · simp only [ite_eq_left az,ite_eq_right bz,ite_eq_right bo] at same
            exact False.elim (ends same)
      · by_cases ao : a.val=1
        · by_cases bz : b.val=0
          · simp only [ite_eq_right az,ite_eq_left ao,ite_eq_left bz] at same
            exact False.elim (fresh i same.symm)
          · by_cases bo : b.val=1
            · exact Fin.ext (by omega)
            · simp only [ite_eq_right az,ite_eq_left ao,ite_eq_right bz,ite_eq_right bo] at same
              exact False.elim (fresh j same.symm)
        · by_cases bz : b.val=0
          · simp only [ite_eq_right az,ite_eq_right ao,ite_eq_left bz] at same
            exact False.elim (ends same.symm)
          · by_cases bo : b.val=1
            · simp only [ite_eq_right az,ite_eq_right ao,ite_eq_right bz,ite_eq_left bo] at same
              exact False.elim (fresh j same)
            · exact Fin.ext (by omega)
    step := by
      intro t
      by_cases zero : t.val=0
      · simpa only [ite_eq_left zero,ite_eq_right (show t.val+1 ≠ 0 by omega),
          ite_eq_left (show t.val+1=1 by omega)] using enter
      · have one : t.val=1 := by have := t.isLt;omega
        simpa only [ite_eq_right zero,ite_eq_left one,ite_eq_right (show t.val+1 ≠ 0 by omega),
          ite_eq_right (show t.val+1 ≠ 1 by omega)] using exit }
  have interiorFresh : ∀ t : Fin 3,0 < t.val → t.val < 2 → ∀ k,Q.vertex k ≠ S.vertex t := by
    intro t lower upper k
    have one : t.val=1 := by omega
    simpa only [S,ite_eq_right (show t.val ≠ 0 by omega),ite_eq_left one] using fresh k
  obtain ⟨R,first,last,inside⟩ := replace_segment Q S (by decide) i j (by omega)
    (by simp [S]) (by simp [S]) interiorFresh
  have ji := j.isLt
  refine ⟨q-j.val+i.val+2,rfl,by omega,by omega,R,first,last,?_⟩
  intro t
  rcases inside t with old | ⟨k,lower,upper,same⟩
  · exact Or.inl old
  · right
    have one : k.val=1 := by omega
    simpa only [S,ite_eq_right (show k.val ≠ 0 by omega),ite_eq_left one] using same

#check replace_segment
#print axioms replace_segment
#check chord_shortcut
#print axioms chord_shortcut
#check fresh_shortcut
#print axioms fresh_shortcut
end Erdos556External.PathSegmentSplice
