module
public meta import Lean.PrivateName
import all Erdos556External.TwoPathJoin
import Lean

/-! Christian Hissibini, private. Join two simple paths at their
unique common endpoint. The resulting support records the original
indices, excluding the repeated endpoint from the first path. -/
namespace Erdos556External.JoinAtPathEndpoint

open Erdos556.OddWindows
open Erdos556.OddReturn (joinedVertex)
set_option autoImplicit false
universe u

macro "pathJoinFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathJoin name.getId))

theorem join {V : Type u} {edge : V→V→Prop} {p q : Nat}
    (P : Path edge (p+1)) (Q : Path edge (q+1)) (positive : 0<p)
    (touch : P.vertex ⟨p,by omega⟩=Q.vertex ⟨0,by omega⟩)
    (only : ∀ i j,P.vertex i=Q.vertex j → i.val=p ∧ j.val=0) :
    ∃ R : Path edge (p+q+1),
      R.vertex ⟨0,by omega⟩=P.vertex ⟨0,by omega⟩ ∧
      R.vertex ⟨p+q,by omega⟩=Q.vertex ⟨q,by omega⟩ ∧
      ∀ k,(∃ i : Fin (p+1),i.val<p ∧ R.vertex k=P.vertex i) ∨
        (∃ j : Fin (q+1),R.vertex k=Q.vertex j) := by
  let trim : Path edge p := {
    vertex := fun i=>P.vertex ⟨i.val,by have h:=i.isLt;omega⟩
    injective := fun i j same=>Fin.ext (congrArg (fun z : Fin (p+1) => z.val) (P.injective same))
    step := fun i=>P.step ⟨i.val,by have h:=i.isLt;omega⟩ }
  have apart (i : Fin p) (j : Fin (q+1)) : trim.vertex i≠Q.vertex j := by
    intro same
    have index := (only ⟨i.val,by have h:=i.isLt;omega⟩ j same).1
    change i.val=p at index
    have room := i.isLt
    omega
  have bridge : edge (trim.vertex ⟨p-1,by omega⟩) (Q.vertex ⟨0,by omega⟩) := by
    rw [←touch]
    change edge (P.vertex ⟨p-1,by omega⟩) (P.vertex ⟨p,by omega⟩)
    have adjacent := P.step ⟨p-1,by omega⟩
    simpa only [show p-1+1=p by omega] using adjacent
  let R := (pathJoinFact% Erdos556External.TwoPathJoin.concatenate)
    positive (by omega : 0<q+1) trim Q apart bridge
  refine ⟨R,?_,?_,?_⟩
  · change joinedVertex trim.vertex Q.vertex ⟨0,by omega⟩=P.vertex ⟨0,by omega⟩
    simp only [joinedVertex,dite_eq_left positive,trim]
  · change joinedVertex trim.vertex Q.vertex ⟨p+q,by omega⟩=Q.vertex ⟨q,by omega⟩
    simp only [joinedVertex,dite_eq_right (show ¬p+q<p by omega),show p+q-p=q by omega]
  intro k
  change (∃ i : Fin (p+1),i.val<p ∧ joinedVertex trim.vertex Q.vertex k=P.vertex i) ∨
    ∃ j : Fin (q+1),joinedVertex trim.vertex Q.vertex k=Q.vertex j
  by_cases head : k.val<p
  · exact Or.inl ⟨⟨k.val,by omega⟩,head,by simp only [joinedVertex,dite_eq_left head,trim]⟩
  exact Or.inr ⟨⟨k.val-p,by have h:=k.isLt;omega⟩,by simp only [joinedVertex,dite_eq_right head]⟩

theorem reverse {V : Type u} {edge : V→V→Prop} {q : Nat}
    (symm : ∀ a b,edge a b → edge b a) (P : Path edge (q+1)) :
    ∃ Q : Path edge (q+1),Q.vertex ⟨0,by omega⟩=P.vertex ⟨q,by omega⟩ ∧
      Q.vertex ⟨q,by omega⟩=P.vertex ⟨0,by omega⟩ ∧
      ∀ i,∃ j,Q.vertex i=P.vertex j := by
  let Q := (pathJoinFact% Erdos556External.TwoPathJoin.reversePath) symm P
  refine ⟨Q,?_,?_,?_⟩
  · change P.vertex ⟨q+1-1-0,by omega⟩=P.vertex ⟨q,by omega⟩
    exact congrArg P.vertex (Fin.ext (by dsimp only;omega))
  · change P.vertex ⟨q+1-1-q,by omega⟩=P.vertex ⟨0,by omega⟩
    exact congrArg P.vertex (Fin.ext (by dsimp only;omega))
  intro i
  exact ⟨_,rfl⟩

#print axioms join
#print axioms reverse

end Erdos556External.JoinAtPathEndpoint
