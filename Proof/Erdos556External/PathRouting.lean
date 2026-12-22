module
import all Erdos556External.PathExtension

/-! Private necessary route constructions for the maximal-path D3 chain.
Christian Hissibini. Supports are not separate scientific progress units.
All path lengths, shared ends and support conditions are explicit. -/
namespace Erdos556External.PathRouting
open Erdos556.OddWindows
open Erdos556External.PathExtension
universe u
set_option autoImplicit false

private def joinVertex {V:Type u} {edge:V → V → Prop} {p q:Nat}
    (P:Path edge (p+1)) (Q:Path edge (q+1)) (t:Fin (p+q+1)):V:=
  if left:t.val ≤ p then P.vertex ⟨t.val,by omega⟩
  else Q.vertex ⟨t.val-p,by have:=t.isLt;omega⟩

/-- Join paths meeting at exactly their prescribed common endpoint.
Zero-edge paths are included. The repeated endpoint is retained only once. -/
def join {V:Type u} {edge:V → V → Prop} {p q:Nat}
    (P:Path edge (p+1)) (Q:Path edge (q+1))
    (shared:P.vertex ⟨p,by omega⟩=Q.vertex ⟨0,by omega⟩)
    (meet:∀i j,P.vertex i=Q.vertex j → i.val=p ∧ j.val=0):Path edge (p+q+1) where
  vertex:=joinVertex P Q
  injective:=by
    intro i j same
    have hi:=i.isLt
    have hj:=j.isLt
    unfold joinVertex at same
    by_cases leftI:i.val ≤ p <;> by_cases leftJ:j.val ≤ p
    · simp only [dite_eq_left leftI,dite_eq_left leftJ] at same
      have values:=congrArg Fin.val (P.injective same)
      change i.val=j.val at values
      exact Fin.ext values
    · simp only [dite_eq_left leftI,dite_eq_right leftJ] at same
      have endpoint:=meet _ _ same
      change i.val=p ∧ j.val-p=0 at endpoint
      omega
    · simp only [dite_eq_right leftI,dite_eq_left leftJ] at same
      have endpoint:=meet _ _ same.symm
      change j.val=p ∧ i.val-p=0 at endpoint
      omega
    · simp only [dite_eq_right leftI,dite_eq_right leftJ] at same
      have values:=congrArg Fin.val (Q.injective same)
      change i.val-p=j.val-p at values
      exact Fin.ext (by omega)
  step:=by
    intro t
    have ht:=t.isLt
    by_cases before:t.val < p
    · have here:t.val ≤ p:=by omega
      have next:t.val+1 ≤ p:=by omega
      simpa only [joinVertex,dite_eq_left here,dite_eq_left next] using P.step ⟨t.val,by omega⟩
    · by_cases boundary:t.val=p
      · have here:t.val ≤ p:=by omega
        have next:¬t.val+1 ≤ p:=by omega
        have index:t.val+1-p=1:=by omega
        have step:=Q.step ⟨0,by omega⟩
        rw [←shared] at step
        have clean:p+1-p=1:=by omega
        simpa only [joinVertex,boundary,dite_eq_left (Nat.le_refl p),dite_eq_right (show ¬p+1 ≤ p by omega),clean] using step
      · have here:¬t.val ≤ p:=by omega
        have next:¬t.val+1 ≤ p:=by omega
        have index:t.val+1-p=(t.val-p)+1:=by omega
        simpa only [joinVertex,dite_eq_right here,dite_eq_right next,index] using Q.step ⟨t.val-p,by omega⟩

theorem join_first {V:Type u} {edge:V → V → Prop} {p q:Nat}
    (P:Path edge (p+1)) (Q:Path edge (q+1))
    (shared:P.vertex ⟨p,by omega⟩=Q.vertex ⟨0,by omega⟩)
    (meet:∀i j,P.vertex i=Q.vertex j → i.val=p ∧ j.val=0):
    (join P Q shared meet).vertex ⟨0,by omega⟩=P.vertex ⟨0,by omega⟩ := by
  simp only [join,joinVertex,dite_eq_left (Nat.zero_le p)]

theorem join_last {V:Type u} {edge:V → V → Prop} {p q:Nat}
    (P:Path edge (p+1)) (Q:Path edge (q+1))
    (shared:P.vertex ⟨p,by omega⟩=Q.vertex ⟨0,by omega⟩)
    (meet:∀i j,P.vertex i=Q.vertex j → i.val=p ∧ j.val=0):
    (join P Q shared meet).vertex ⟨p+q,by omega⟩=Q.vertex ⟨q,by omega⟩ := by
  by_cases zero:q=0
  · subst q
    simpa only [join,joinVertex,Nat.add_zero,dite_eq_left (Nat.le_refl p)] using shared
  · have right:¬p+q ≤ p:=by omega
    have index:p+q-p=q:=by omega
    simp only [join,joinVertex,dite_eq_right right,index]

theorem join_support {V:Type u} {edge:V → V → Prop} {p q:Nat}
    (P:Path edge (p+1)) (Q:Path edge (q+1))
    (shared:P.vertex ⟨p,by omega⟩=Q.vertex ⟨0,by omega⟩)
    (meet:∀i j,P.vertex i=Q.vertex j → i.val=p ∧ j.val=0)
    (t:Fin (p+q+1)):
    (∃i,(join P Q shared meet).vertex t=P.vertex i) ∨
    (∃j,(join P Q shared meet).vertex t=Q.vertex j) := by
  by_cases left:t.val ≤ p
  · exact Or.inl ⟨⟨t.val,by omega⟩,by simp only [join,joinVertex,dite_eq_left left]⟩
  · exact Or.inr ⟨⟨t.val-p,by have:=t.isLt;omega⟩,by simp only [join,joinVertex,dite_eq_right left]⟩

/-- Delete the first vertex of a nontrivial path. A one-edge path becomes
a zero-edge path; no such route is discarded. -/
def tail {V:Type u} {edge:V → V → Prop} {q:Nat}
    (P:Path edge (q+1)) (positive:1 ≤ q):Path edge (q-1+1) where
  vertex i:=P.vertex ⟨i.val+1,by have:=i.isLt;omega⟩
  injective:=by
    intro i j same
    have values:=congrArg Fin.val (P.injective same)
    change i.val+1=j.val+1 at values
    exact Fin.ext (by omega)
  step:=by
    intro i
    have hi:=i.isLt
    have step:=P.step ⟨i.val+1,by omega⟩
    exact step

theorem tail_first {V:Type u} {edge:V → V → Prop} {q:Nat}
    (P:Path edge (q+1)) (positive:1 ≤ q):
    (tail P positive).vertex ⟨0,by omega⟩=P.vertex ⟨1,by omega⟩:=rfl

theorem tail_last {V:Type u} {edge:V → V → Prop} {q:Nat}
    (P:Path edge (q+1)) (positive:1 ≤ q):
    (tail P positive).vertex ⟨q-1,by omega⟩=P.vertex ⟨q,by omega⟩ := by
  change P.vertex ⟨q-1+1,by omega⟩=P.vertex ⟨q,by omega⟩
  apply congrArg P.vertex
  apply Fin.ext
  change q-1+1=q
  omega

/-- The real path segment between either ordering of two separated
positions, with orientation chosen to match the requested endpoints. -/
theorem between {V:Type u} {edge:V → V → Prop} {q:Nat}
    (symm:∀x y,edge x y → edge y x) (Q:Path edge (q+1))
    (a b:Fin (q+1)) (far:a.val+3 ≤ b.val ∨ b.val+3 ≤ a.val):
    ∃r:Nat,3 ≤ r ∧ ∃S:Path edge (r+1),
      S.vertex ⟨0,by omega⟩=Q.vertex a ∧
      S.vertex ⟨r,by omega⟩=Q.vertex b ∧
      ∀j,∃i,S.vertex j=Q.vertex i := by
  rcases far with forward|backward
  · let r:=b.val-a.val
    let S:=Q.window (D:=r) ⟨a.val,by have:=b.isLt;omega⟩
    refine ⟨r,by omega,S,?_,?_,?_⟩
    · change Q.vertex ⟨a.val+0,by have:=a.isLt;omega⟩=Q.vertex a
      apply congrArg Q.vertex
      apply Fin.ext
      change a.val+0=a.val
      omega
    · change Q.vertex ⟨a.val+r,by have:=b.isLt;omega⟩=Q.vertex b
      apply congrArg Q.vertex
      apply Fin.ext
      change a.val+r=b.val
      dsimp only [r]
      omega
    · intro j
      exact ⟨⟨a.val+j.val,by have:=j.isLt;have:=b.isLt;dsimp only [r] at *;omega⟩,rfl⟩
  · let r:=a.val-b.val
    let T:=Q.window (D:=r) ⟨b.val,by have:=a.isLt;omega⟩
    let S:=reversed symm T
    refine ⟨r,by omega,S,?_,?_,?_⟩
    · change Q.vertex ⟨b.val+(r-0),by have:=a.isLt;dsimp only [r];omega⟩=Q.vertex a
      apply congrArg Q.vertex
      apply Fin.ext
      change b.val+(r-0)=a.val
      dsimp only [r]
      omega
    · change Q.vertex ⟨b.val+(r-r),by have:=b.isLt;omega⟩=Q.vertex b
      apply congrArg Q.vertex
      apply Fin.ext
      change b.val+(r-r)=b.val
      omega
    · intro j
      exact ⟨⟨b.val+(r-j.val),by have:=j.isLt;have:=a.isLt;dsimp only [r] at *;omega⟩,rfl⟩

#check join
#print axioms join
#check tail
#print axioms tail
#check between
#print axioms between
end Erdos556External.PathRouting
