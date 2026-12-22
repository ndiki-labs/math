module
import all Erdos556External.Even47DetourIncidence

namespace Erdos556External.C64CrossFans

open Erdos556.OddWindows TwoPathExtension
open ThreeSegmentFan (Exterior)
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe u

theorem extend {V : Type u} {edge : V→V→Prop} {p q : Nat}
    (symm : ∀ a b,edge a b→edge b a)
    (P : Path edge (p+1)) (Q : Path edge (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (h : Nat) (room : h+3≤q)
    (x y : Exterior P Q apart) (different : x.val≠y.val)
    (xFirst : edge x.val.val (Q.vertex ⟨h,by omega⟩))
    (xThird : edge x.val.val (Q.vertex ⟨h+2,by omega⟩))
    (ySecond : edge y.val.val (Q.vertex ⟨h+1,by omega⟩))
    (yFourth : edge y.val.val (Q.vertex ⟨h+3,by omega⟩)) : OutsideExtension P Q := by
  let vertex (k : Nat) : V :=
    if old : k≤q then Q.vertex ⟨k,by omega⟩ else if k=q+1 then x.val.val else y.val.val
  let route (k : Nat) : Nat :=
    if k≤h then k else if k=h+1 then q+1 else if k=h+2 then h+2
    else if k=h+3 then h+1 else if k=h+4 then q+2 else k-2
  have old (j : Nat) (valid : j≤q) : vertex j=Q.vertex ⟨j,by omega⟩ := by
    simp [vertex,valid]
  have firstFan : vertex (q+1)=x.val.val := by simp [vertex]
  have secondFan : vertex (q+2)=y.val.val := by simp [vertex]
  have routeExceeds (j : Nat) (after : h+5≤j) : route j=j-2 := by
    have a : ¬j≤h := by omega
    have b : j≠h+1 := by omega
    have c : j≠h+2 := by omega
    have d : j≠h+3 := by omega
    have e : j≠h+4 := by omega
    simp [route,a,b,c,d,e]
  have onRoute (j : Nat) (valid : j≤q+2) : route j≤q+2 := by
    dsimp only [route]
    split <;> try omega
    split <;> try omega
    split <;> try omega
    split <;> try omega
    split <;> omega
  have labelInj (a b : Nat) (al : a≤q+2) (bl : b≤q+2) (same : vertex a=vertex b) : a=b := by
    by_cases aOld : a≤q
    · rw [old a aOld] at same
      by_cases bOld : b≤q
      · rw [old b bOld] at same
        exact congrArg Fin.val (Q.injective same)
      have shape : b=q+1 ∨ b=q+2 := by omega
      rcases shape with rfl|rfl
      · rw [firstFan] at same
        exact False.elim (x.property ⟨a,by omega⟩ (Subtype.ext same))
      rw [secondFan] at same
      exact False.elim (y.property ⟨a,by omega⟩ (Subtype.ext same))
    by_cases bOld : b≤q
    · rw [old b bOld] at same
      have shape : a=q+1 ∨ a=q+2 := by omega
      rcases shape with rfl|rfl
      · rw [firstFan] at same
        exact False.elim (x.property ⟨b,by omega⟩ (Subtype.ext same.symm))
      rw [secondFan] at same
      exact False.elim (y.property ⟨b,by omega⟩ (Subtype.ext same.symm))
    have as : a=q+1 ∨ a=q+2 := by omega
    have bs : b=q+1 ∨ b=q+2 := by omega
    rcases as with rfl|rfl <;> rcases bs with rfl|rfl
    · rfl
    · rw [firstFan,secondFan] at same
      exact False.elim (different (Subtype.ext same))
    · rw [secondFan,firstFan] at same
      exact False.elim (different (Subtype.ext same.symm))
    rfl
  have takes0 : route h=h := by simp [route]
  have takes1 : route (h+1)=q+1 := by simp [route]
  have takes2 : route (h+2)=h+2 := by
    have a : ¬h+2≤h := by omega
    simp [route,a]
  have takes3 : route (h+3)=h+1 := by
    have a : ¬h+3≤h := by omega
    simp [route,a]
  have takes4 : route (h+4)=q+2 := by
    have a : ¬h+4≤h := by omega
    simp [route,a]
  have takes5 : route (h+5)=h+3 := by
    rw [routeExceeds _ (by omega)]
    omega
  have stages (j : Nat) : (j≤h ∧ route j=j) ∨ (j=h+1 ∧ route j=q+1) ∨
      (j=h+2 ∧ route j=h+2) ∨ (j=h+3 ∧ route j=h+1) ∨
      (j=h+4 ∧ route j=q+2) ∨ (h+5≤j ∧ route j=j-2) := by
    by_cases first : j≤h
    · exact Or.inl ⟨first,by simp [route,first]⟩
    have cases : j=h+1 ∨ j=h+2 ∨ j=h+3 ∨ j=h+4 ∨ h+5≤j := by omega
    rcases cases with rfl|rfl|rfl|rfl|after
    · exact Or.inr (Or.inl ⟨rfl,takes1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,takes2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,takes3⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,takes4⟩))))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨after,routeExceeds j after⟩))))
  have routeInj (a b : Nat) (al : a≤q+2) (bl : b≤q+2) (same : route a=route b) : a=b := by
    rcases stages a with ⟨ha,va⟩|⟨ha,va⟩|⟨ha,va⟩|⟨ha,va⟩|⟨ha,va⟩|⟨ha,va⟩ <;>
    rcases stages b with ⟨hb,vb⟩|⟨hb,vb⟩|⟨hb,vb⟩|⟨hb,vb⟩|⟨hb,vb⟩|⟨hb,vb⟩ <;>
    omega
  have step (j : Fin (q+2)) : edge (vertex (route j.val)) (vertex (route (j.val+1))) := by
    have valid := j.isLt
    have oldStep (k : Nat) (bound : k<q) : edge (vertex k) (vertex (k+1)) := by
      rw [old k (by omega),old (k+1) (by omega)]
      exact Q.step ⟨k,bound⟩
    obtain left|right|here|here|here|here|here :
        j.val<h ∨ h+5≤j.val ∨ j.val=h ∨ j.val=h+1 ∨ j.val=h+2 ∨ j.val=h+3 ∨ j.val=h+4 := by omega
    · have l : j.val≤h := by omega
      have r : j.val+1≤h := by omega
      simpa [route,l,r] using oldStep j.val (by omega)
    · rw [routeExceeds _ right,routeExceeds _ (by omega)]
      have shift : (j.val+1)-2=(j.val-2)+1 := by omega
      rw [shift]
      exact oldStep (j.val-2) (by omega)
    · rw [here,takes0,takes1,old h (by omega),firstFan]
      exact symm _ _ xFirst
    · rw [here,takes1,takes2,firstFan,old (h+2) (by omega)]
      exact xThird
    · rw [here,takes2,takes3,old (h+2) (by omega),old (h+1) (by omega)]
      exact symm _ _ (Q.step ⟨h+1,by omega⟩)
    · rw [here,takes3,takes4,old (h+1) (by omega),secondFan]
      exact symm _ _ ySecond
    rw [here,takes4,takes5,secondFan,old (h+3) (by omega)]
    exact yFourth
  let W : Path edge (q+2+1) :=
    ⟨fun i=>vertex (route i.val),fun i j eq=>Fin.ext
        (routeInj i.val j.val (by omega) (by omega)
          (labelInj _ _ (onRoute _ (by omega)) (onRoute _ (by omega)) eq)),step⟩
  refine ⟨2,by decide,by decide,W,?_,?_,?_⟩
  · change vertex (route 0)=Q.vertex ⟨0,by omega⟩
    have begin : route 0=0 := by simp [route]
    rw [begin,old 0 (by omega)]
  · change vertex (route (q+2))=Q.vertex ⟨q,by omega⟩
    have last : route (q+2)=q := by
      rw [routeExceeds _ (by omega)]
      omega
    rw [last,old q (by omega)]
  intro i j
  change P.vertex i≠vertex (route j.val)
  have valid := onRoute j.val (by omega)
  by_cases known : route j.val≤q
  · rw [old _ known]
    exact apart i _
  have cases : route j.val=q+1 ∨ route j.val=q+2 := by omega
  rcases cases with left|right
  · rw [left,firstFan]
    exact x.val.property i
  rw [right,secondFan]
  exact y.val.property i

#print axioms extend
end Erdos556External.C64CrossFans
