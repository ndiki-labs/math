module
import all Odd35LocalRoute

namespace Erdos556External.WeightedWindowSplice
open Erdos556.OddWindows PathExtension
set_option autoImplicit false
universe u

theorem replace {V : Type u} {E : V→V→Prop} {q d start : Nat}
    (T : Path E (q+1)) (R : Path E (7+d+1)) (room : start+7≤q)
    (lo : 1≤d) (hi : d≤2)
    (first : R.vertex 0=T.vertex ⟨start,by omega⟩)
    (last : R.vertex ⟨7+d,by omega⟩=T.vertex ⟨start+7,by omega⟩)
    (away : ∀ (i : Fin (q+1)) (j : Fin (7+d+1)),
      (i.val<start ∨ start+7 < i.val) → T.vertex i≠R.vertex j) :
    Extends T := by
  let visit (k : Fin (q+d+1)) : V :=
    if early : k.val<start then T.vertex ⟨k.val,by omega⟩
    else if middle : k.val≤start+7+d then R.vertex ⟨k.val-start,by omega⟩
    else T.vertex ⟨k.val-d,by have := k.isLt;omega⟩
  have early (k : Fin (q+d+1)) (h : k.val<start) :
      visit k=T.vertex ⟨k.val,by omega⟩ := by simp [visit,h]
  have body (k : Fin (q+d+1)) (a : start≤k.val) (b : k.val≤start+7+d) :
      visit k=R.vertex ⟨k.val-start,by omega⟩ := by simp [visit,show ¬k.val<start by omega,b]
  have late (k : Fin (q+d+1)) (h : start+7+d<k.val) :
      visit k=T.vertex ⟨k.val-d,by have := k.isLt;omega⟩ := by
    simp [visit,show ¬k.val<start by omega,show ¬k.val≤start+7+d by omega]
  have once : Function.Injective visit := by
    intro a b equal
    have aa := a.isLt
    have bb := b.isLt
    have ca : a.val<start ∨ (start≤a.val ∧ a.val≤start+7+d) ∨ start+7+d<a.val := by omega
    have cb : b.val<start ∨ (start≤b.val ∧ b.val≤start+7+d) ∨ start+7+d<b.val := by omega
    rcases ca with a₁|⟨a₂,a₃⟩|a₄ <;> rcases cb with b₁|⟨b₂,b₃⟩|b₄
    all_goals first | rw [early a a₁] at equal | rw [body a a₂ a₃] at equal | rw [late a a₄] at equal
    all_goals first | rw [early b b₁] at equal | rw [body b b₂ b₃] at equal | rw [late b b₄] at equal
    all_goals first
      | exact Fin.ext (by have eq := congrArg Fin.val (T.injective equal); dsimp at eq; omega)
      | exact Fin.ext (by have eq := congrArg Fin.val (R.injective equal); dsimp at eq; omega)
      | exact (away _ _ (by dsimp;omega) equal).elim
      | exact (away _ _ (by dsimp;omega) equal.symm).elim
  have step (k : Fin (q+d)) : E (visit k.castSucc) (visit k.succ) := by
    have bound := k.isLt
    have pos0 : k.castSucc.val=k.val := rfl
    have pos1 : k.succ.val=k.val+1 := rfl
    rcases (show k.val+1<start ∨ k.val+1=start ∨
        (start≤k.val ∧ k.val<start+7+d) ∨ k.val=start+7+d ∨ start+7+d<k.val by omega)
        with p₁|p₂|⟨p₃,p₄⟩|p₅|p₆
    · rw [early _ (by omega),early _ (by omega)]
      exact T.step ⟨k.val,by omega⟩
    · rw [early _ (by omega),body _ (by omega) (by omega)]
      have eq0 : (⟨k.succ.val-start,by omega⟩ : Fin (7+d+1))=0 := Fin.ext (by change k.val+1-start=0; omega)
      rw [eq0,first]
      have eq1 : (⟨start,by omega⟩ : Fin (q+1))=(⟨k.val,by omega⟩ : Fin q).succ := Fin.ext (by change start=k.val+1; omega)
      rw [eq1]
      exact T.step ⟨k.val,by omega⟩
    · rw [body _ (by omega) (by omega),body _ (by omega) (by omega)]
      have edge := R.step ⟨k.val-start,by omega⟩
      have eq : (⟨k.succ.val-start,by omega⟩ : Fin (7+d+1))=(⟨k.val-start,by omega⟩ : Fin (7+d)).succ :=
        Fin.ext (by change k.val+1-start=(k.val-start)+1; omega)
      rw [eq]
      exact edge
    · rw [body _ (by omega) (by omega),late _ (by omega)]
      have eq0 : (⟨k.castSucc.val-start,by omega⟩ : Fin (7+d+1))=⟨7+d,by omega⟩ := Fin.ext (by change k.val-start=7+d; omega)
      rw [eq0,last]
      have eq1 : (⟨k.succ.val-d,by omega⟩ : Fin (q+1))=(⟨start+7,by omega⟩ : Fin q).succ := Fin.ext (by change k.val+1-d=start+7+1; omega)
      rw [eq1]
      exact T.step ⟨start+7,by omega⟩
    · rw [late _ (by omega),late _ (by omega)]
      have edge := T.step ⟨k.val-d,by omega⟩
      have eq : (⟨k.succ.val-d,by omega⟩ : Fin (q+1))=(⟨k.val-d,by omega⟩ : Fin q).succ :=
        Fin.ext (by change k.val+1-d=(k.val-d)+1;omega)
      rw [eq]
      exact edge
  refine ⟨d,lo,hi,⟨visit,once,step⟩,?_,?_⟩
  · change visit 0=T.vertex 0
    by_cases zero : start=0
    · rw [body _ (by simp [zero]) (by change 0≤start+7+d;omega)]
      have atZero : (⟨(0 : Fin (q+d+1)).val-start,by change 0-start<7+d+1; omega⟩ : Fin (7+d+1))=0 := Fin.ext (by simp)
      rw [atZero,first]
      exact congrArg T.vertex (Fin.ext zero)
    exact early 0 (by change 0<start;omega)
  change visit ⟨q+d,by omega⟩=T.vertex ⟨q,by omega⟩
  by_cases atLast : start+7=q
  · rw [body _ (by change start≤q+d; omega) (by change q+d≤start+7+d; omega)]
    have eq : (⟨q+d-start,by omega⟩ : Fin (7+d+1))=⟨7+d,by omega⟩ := Fin.ext (by change q+d-start=7+d; omega)
    rw [eq,last]
    exact congrArg T.vertex (Fin.ext atLast)
  rw [late _ (by change start+7+d<q+d; omega)]
  exact congrArg T.vertex (Fin.ext (by simp))

#print axioms replace
end Erdos556External.WeightedWindowSplice
