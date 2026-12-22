module
import Mathlib.Logic.Equiv.Defs

/-! Christian Hissibini, private. Reversing a single interval of a
Hamilton order keeps both ends and rewires exactly its two boundary
edges. The internal and exterior positions retain original edges. -/
namespace Erdos556External.HamiltonOrderReversal

set_option autoImplicit false
set_option warningAsError true
universe u

def reverseInterval {n : Nat} (lo hi : Nat) (i : Fin n) : Fin n :=
  if h : hi<n ∧ lo≤i.val ∧ i.val≤hi then ⟨lo+hi-i.val,by omega⟩ else i

theorem reverse_inside {n lo hi : Nat} (i : Fin n) (bound : hi<n)
    (inside : lo≤i.val ∧ i.val≤hi) :
    (reverseInterval lo hi i).val=lo+hi-i.val := by
  have active : hi<n ∧ lo≤i.val ∧ i.val≤hi := ⟨bound,inside⟩
  rw [reverseInterval,dite_eq_left active]

theorem reverse_outside {n lo hi : Nat} (i : Fin n) (outside : ¬(lo≤i.val ∧ i.val≤hi)) :
    reverseInterval lo hi i=i := by
  have inactive : ¬(hi<n ∧ lo≤i.val ∧ i.val≤hi) := fun h => outside h.2
  rw [reverseInterval,dite_eq_right inactive]

theorem reverse_involutive {n : Nat} (lo hi : Nat) (i : Fin n) :
    reverseInterval lo hi (reverseInterval lo hi i) = i := by
  by_cases bound : hi<n
  · by_cases inside : lo≤i.val ∧ i.val≤hi
    · have position := reverse_inside i bound inside
      have stays : lo≤(reverseInterval lo hi i).val ∧ (reverseInterval lo hi i).val≤hi := by omega
      apply Fin.ext
      rw [reverse_inside _ bound stays,position]
      omega
    · rw [reverse_outside i inside,reverse_outside i inside]
  · have unchanged : reverseInterval lo hi i=i := by
      have inactive : ¬(hi<n ∧ lo≤i.val ∧ i.val≤hi) := fun h => bound h.1
      rw [reverseInterval,dite_eq_right inactive]
    rw [unchanged,unchanged]

def reversal {n : Nat} (lo hi : Nat) : Fin n ≃ Fin n :=
  { toFun := reverseInterval lo hi
    invFun := reverseInterval lo hi
    left_inv := reverse_involutive lo hi
    right_inv := reverse_involutive lo hi }

theorem heal_gap {V : Type u} {n defect first last : Nat}
    (adj : V → V → Prop) (symmetric : ∀ {x y}, adj x y → adj y x)
    (f : Fin n ≃ V)
    (bounds : first<last ∧ last+1<n) (mark : defect=first ∨ defect=last)
    (ok : ∀ i : Nat,∀ hi : i+1<n,i≠defect →
      adj (f ⟨i,by omega⟩) (f ⟨i+1,hi⟩))
    (left : adj (f ⟨first,by omega⟩) (f ⟨last,by omega⟩))
    (right : adj (f ⟨first+1,by omega⟩) (f ⟨last+1,by omega⟩)) :
    ∃ g : Fin n ≃ V,
      g ⟨0,by omega⟩=f ⟨0,by omega⟩ ∧
      g ⟨n-1,by omega⟩=f ⟨n-1,by omega⟩ ∧
      ∀ i : Nat,∀ hi : i+1<n,adj (g ⟨i,by omega⟩) (g ⟨i+1,hi⟩) := by
  let g := (reversal (n := n) (first+1) last).trans f
  have atZero : reverseInterval (first+1) last (⟨0,by omega⟩ : Fin n)=⟨0,by omega⟩ :=
    reverse_outside _ (by simp)
  have atLast : reverseInterval (first+1) last (⟨n-1,by omega⟩ : Fin n)=⟨n-1,by omega⟩ :=
    reverse_outside _ (by change ¬(_≤n-1 ∧ n-1≤_);omega)
  refine ⟨g,congrArg f atZero,congrArg f atLast,?_⟩
  intro i hi
  let a : Fin n := ⟨i,by omega⟩
  let b : Fin n := ⟨i+1,hi⟩
  change adj (f (reverseInterval (first+1) last a)) (f (reverseInterval (first+1) last b))
  by_cases entry : i=first
  · have outward := reverse_outside (lo := first+1) (hi := last) a
      (by dsimp only [a];omega)
    have inward : reverseInterval (first+1) last b=⟨last,by omega⟩ := by
      apply Fin.ext
      rw [reverse_inside b (by omega) (by dsimp only [b];omega)]
      dsimp only [b]
      omega
    rw [outward,inward]
    rw [show a=⟨first,by omega⟩ from Fin.ext entry]
    exact left
  by_cases exit : i=last
  · have inward : reverseInterval (first+1) last a=⟨first+1,by omega⟩ := by
      apply Fin.ext
      rw [reverse_inside a (by omega) (by dsimp only [a];omega)]
      dsimp only [a]
      omega
    have outward := reverse_outside (lo := first+1) (hi := last) b
      (by dsimp only [b];omega)
    rw [inward,outward]
    rw [show b=⟨last+1,by omega⟩ from Fin.ext (by dsimp only [b];omega)]
    exact right
  by_cases inner : first+1≤i ∧ i+1≤last
  · let k := first+1+last-(i+1)
    have kRoom : k+1<n := by dsimp only [k];omega
    have kNotDefect : k≠defect := by
      have kStock : first<k ∧ k<last := by dsimp only [k];omega
      rcases mark with eq | eq <;> omega
    have back : reverseInterval (first+1) last b=⟨k,by omega⟩ := by
      apply Fin.ext
      rw [reverse_inside b (by omega) (by dsimp only [b];omega)]
    have front : reverseInterval (first+1) last a=⟨k+1,kRoom⟩ := by
      apply Fin.ext
      rw [reverse_inside a (by omega) (by dsimp only [a];omega)]
      dsimp only [a,k]
      omega
    rw [front,back]
    exact symmetric (ok k kRoom kNotDefect)
  have outerA := reverse_outside (lo := first+1) (hi := last) a
    (by dsimp only [a];omega)
  have outerB := reverse_outside (lo := first+1) (hi := last) b
    (by dsimp only [b];omega)
  rw [outerA,outerB]
  exact ok i hi (by rcases mark with eq | eq <;> omega)

#print axioms heal_gap

end Erdos556External.HamiltonOrderReversal
