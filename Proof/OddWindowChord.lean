module
import all OddDetourWitnessBounds

namespace Erdos556External.OddWindowChord
open Erdos556.OddWindows PathExtension
set_option autoImplicit false
universe u

/-- Insert a fresh common neighbour of two positions and reverse the
intervening segment before rejoining at the next vertex. -/
theorem extend_right {V : Type u} {edge : V → V → Prop} {q : Nat}
    (symm : ∀ x y,edge x y → edge y x) (Q : Path edge (q+1))
    {i j : Nat} (ordered : i < j) (room : j < q) (z : V) (fresh : ∀ v,Q.vertex v≠z)
    (first : edge (Q.vertex ⟨i,by omega⟩) z)
    (last : edge z (Q.vertex ⟨j,by omega⟩))
    (chord : edge (Q.vertex ⟨i+1,by omega⟩) (Q.vertex ⟨j+1,by omega⟩)) :
    Extends Q := by
  let visit (k : Fin (q+2)) : V :=
    if beforePrefix : k.val ≤ i then Q.vertex ⟨k.val,by omega⟩
    else if atNew : k.val=i+1 then z
    else if reverse : k.val ≤ j+1 then Q.vertex ⟨j+i+2-k.val,by omega⟩
    else Q.vertex ⟨k.val-1,by have hi:=k.isLt;omega⟩
  have atPrefix (k : Fin (q+2)) (h : k.val ≤ i) :
      visit k=Q.vertex ⟨k.val,by omega⟩ := by simp [visit,h]
  have atFresh (k : Fin (q+2)) (h : k.val=i+1) :
      visit k=z := by simp [visit,h,show ¬k.val ≤ i by omega]
  have atReverse (k : Fin (q+2)) (lo : i+2 ≤ k.val) (hi : k.val ≤ j+1) :
      visit k=Q.vertex ⟨j+i+2-k.val,by omega⟩ := by
    simp [visit,show ¬k.val ≤ i by omega,show k.val≠i+1 by omega,hi]
  have atTail (k : Fin (q+2)) (h : j+2 ≤ k.val) :
      visit k=Q.vertex ⟨k.val-1,by have hi:=k.isLt;omega⟩ := by
    simp [visit,show ¬k.val ≤ i by omega,show k.val≠i+1 by omega,show ¬k.val ≤ j+1 by omega]
  have once : Function.Injective visit := by
    intro a b same
    have acases : a.val ≤ i ∨ a.val=i+1 ∨ (i+2 ≤ a.val ∧ a.val ≤ j+1) ∨ j+2 ≤ a.val := by omega
    have bcases : b.val ≤ i ∨ b.val=i+1 ∨ (i+2 ≤ b.val ∧ b.val ≤ j+1) ∨ j+2 ≤ b.val := by omega
    have aa:=a.isLt
    have bb:=b.isLt
    rcases acases with a₀|a₁|⟨a₂,a₃⟩|a₄ <;> rcases bcases with b₀|b₁|⟨b₂,b₃⟩|b₄
    all_goals
      first | rw [atPrefix a a₀] at same | rw [atFresh a a₁] at same |
        rw [atReverse a a₂ a₃] at same | rw [atTail a a₄] at same
    all_goals
      first | rw [atPrefix b b₀] at same | rw [atFresh b b₁] at same |
        rw [atReverse b b₂ b₃] at same | rw [atTail b b₄] at same
    all_goals
      first
      | exact False.elim (fresh _ same)
      | exact False.elim (fresh _ same.symm)
      | have values := congrArg Fin.val (Q.injective same)
        apply Fin.ext
        simp only [Fin.val_mk] at values
        omega
      | exact Fin.ext (by omega)
  have steps (k : Fin (q+1)) : edge (visit k.castSucc) (visit k.succ) := by
    have before := k.isLt
    have left : k.castSucc.val=k.val := rfl
    have right : k.succ.val=k.val+1 := rfl
    rcases (show k.val < i ∨ k.val=i ∨ k.val=i+1 ∨
        (i+2 ≤ k.val ∧ k.val ≤ j) ∨ k.val=j+1 ∨ j+2 ≤ k.val by omega) with
      earlier|atStart|atInsert|⟨reverse,within⟩|atEnd|tail
    · rw [atPrefix _ (by omega),atPrefix _ (by omega)]
      exact Q.step ⟨k.val,by omega⟩
    · rw [atPrefix _ (by omega),atFresh _ (by omega)]
      simpa only [left,atStart] using first
    · rw [atFresh _ (by omega),atReverse _ (by omega) (by omega)]
      have index : j+i+2-k.succ.val=j := by omega
      simpa only [index] using last
    · rw [atReverse _ (by omega) (by omega),atReverse _ (by omega) (by omega)]
      let a : Fin q := ⟨j+i+2-k.succ.val,by omega⟩
      have changeIndex : j+i+2-k.castSucc.val=a.val+1 := by dsimp only [a];omega
      simpa only [changeIndex] using symm _ _ (Q.step a)
    · rw [atReverse _ (by omega) (by omega),atTail _ (by omega)]
      have fromIndex : j+i+2-k.castSucc.val=i+1 := by omega
      have toIndex : k.succ.val-1=j+1 := by omega
      simpa only [fromIndex,toIndex] using chord
    rw [atTail _ (by omega),atTail _ (by omega)]
    let a : Fin q := ⟨k.val-1,by omega⟩
    have fromIndex : k.castSucc.val-1=a.val := rfl
    have toIndex : k.succ.val-1=a.val+1 := by dsimp only [a];omega
    simpa only [fromIndex,toIndex] using Q.step a
  let R : Path edge (q+1+1) := ⟨visit,once,steps⟩
  refine ⟨1,by decide,by decide,R,?_,?_⟩
  · exact atPrefix (⟨0,by omega⟩ : Fin (q+2)) (by change 0 ≤ i;omega)
  have h : (⟨q+1,by omega⟩ : Fin (q+2)).val ≥ j+2 := by change j+2 ≤ q+1;omega
  have endIndex : q+1-1=q := by omega
  simpa only [R,Fin.val_mk,endIndex] using atTail _ h

theorem extend_left {V : Type u} {edge : V → V → Prop} {q : Nat}
    (symm : ∀ x y,edge x y → edge y x) (Q : Path edge (q+1))
    {i j : Nat} (ordered : i < j) (room : j ≤ q) (positive : 1 ≤ i) (z : V) (fresh : ∀ v,Q.vertex v≠z)
    (first : edge (Q.vertex ⟨i,by omega⟩) z)
    (last : edge z (Q.vertex ⟨j,by omega⟩))
    (chord : edge (Q.vertex ⟨i-1,by omega⟩) (Q.vertex ⟨j-1,by omega⟩)) :
    Extends Q := by
  apply PathExtension.extends_reversed symm Q
  apply extend_right symm (PathExtension.reversed symm Q) (i:=q-j) (j:=q-i) (by omega) (by omega)
    z (fun v=> fresh _)
  · have index : q-(q-j)=j := by omega
    simpa only [PathExtension.reversed,Fin.val_mk,index] using symm _ _ last
  · have index : q-(q-i)=i := by omega
    simpa only [PathExtension.reversed,Fin.val_mk,index] using symm _ _ first
  have a : q-(q-j+1)=j-1 := by omega
  have b : q-(q-i+1)=i-1 := by omega
  simpa only [PathExtension.reversed,Fin.val_mk,a,b] using symm _ _ chord

#print axioms extend_right
#print axioms extend_left
end Erdos556External.OddWindowChord
