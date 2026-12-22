module
import all Erdos556External.OddCutOverlap188
import all Erdos556External.UniformOddTail

namespace Erdos556External.C41ExcessTwoOverlap
open Erdos556 OddCutGeometry188
open RamseyC9 (cycleStep)
set_option autoImplicit false

def Independent {n : Nat} (colour : EdgeColouring n) (c : Fin 3) (shore : Finset (Fin n)) : Prop :=
  ∀ a∈shore,∀ b∈shore,a≠b → colour a b≠c

private theorem intersection_bound {n : Nat} (colour : EdgeColouring n) {c d : Fin 3}
    (different : c≠d) (absence : ¬MonochromaticCycle 41 colour)
    (left right : Finset (Fin n)) (first : Independent colour c left) (second : Independent colour d right) :
    (left∩right).card≤40 := by
  classical
  by_contra! room
  have other : ∃ r : Fin 3,∀ e : Fin 3,e≠c → e≠d → e=r := by
    have exhaustive : ∀ (a b : Fin 3),a≠b → ∃ r : Fin 3,∀ e : Fin 3,e≠a → e≠b → e=r := by decide
    exact exhaustive c d different
  obtain ⟨r,unique⟩ := other
  let U := {v : Fin n // v∈left∩right}
  let e := Fintype.equivFin U
  have stock : 41≤Fintype.card U := by rw [Fintype.card_coe];omega
  let send : Fin 41 → Fin n := Subtype.val ∘ e.symm ∘ Fin.castLE stock
  have once : Function.Injective send := Subtype.val_injective.comp (e.symm.injective.comp (Fin.castLE_injective stock))
  apply absence
  refine ⟨send,once,r,?_⟩
  intro i
  have place (j : Fin 41) : send j∈left∩right := (e.symm (Fin.castLE stock j)).property
  have ends : i≠cycleStep i 1 := by
    change i≠(i+1)
    intro eq
    have different : (0 : Fin 41)≠1 := by decide
    exact different (add_left_cancel (show i+0=i+1 by simpa using eq))
  have separate : send i≠send (cycleStep i 1) := fun eq=>ends (once eq)
  exact unique _ (first _ (Finset.mem_inter.mp (place i)).1 _ (Finset.mem_inter.mp (place (cycleStep i 1))).1 separate)
    (second _ (Finset.mem_inter.mp (place i)).2 _ (Finset.mem_inter.mp (place (cycleStep i 1))).2 separate)

private theorem row_border {x y z w : Nat} (total : 77≤x+y+z+w)
    (row : x+y≤16) (above : 16≤x+y) (zCap : z≤40) (wCap : w≤40) :
    264≤x*w+y*z := by
  have a : 21≤z := by omega
  have b : 21≤w := by omega
  have first := Nat.mul_le_mul_left x b
  have second := Nat.mul_le_mul_left y a
  have together := Nat.add_le_add first second
  rw [←Nat.add_mul] at together
  omega

private theorem overlap {x y z w : Nat} (total : 77≤x+y+z+w)
    (r1 : 16≤x+y) (r2 : 16≤z+w) (c1 : 16≤x+z) (c2 : 16≤y+w)
    (hx : x≤40) (hy : y≤40) (hz : z≤40) (hw : w≤40) : 264≤x*w+y*z := by
  by_cases smallR1 : x+y≤16
  · exact row_border total smallR1 r1 hz hw
  by_cases smallR2 : z+w≤16
  · have same := row_border (x:=z) (y:=w) (z:=x) (w:=y) (by omega) smallR2 r2 hx hy
    simpa only [Nat.mul_comm z y,Nat.mul_comm w x,Nat.add_comm] using same
  by_cases smallC1 : x+z≤16
  · have same := row_border (x:=x) (y:=z) (z:=y) (w:=w) (by omega) smallC1 c1 hy hw
    simpa only [Nat.mul_comm z y] using same
  by_cases smallC2 : y+w≤16
  · have same := row_border (x:=y) (y:=w) (z:=x) (w:=z) (by omega) smallC2 c2 hx hz
    simpa only [Nat.mul_comm w x,Nat.add_comm] using same
  exact (by decide : 264≤17*17).trans
    (OddCutOverlap188.from_margins x y z w 17 (by omega) (by omega) (by omega) (by omega) (by omega))

theorem missing {c d : Fin 3} (different : c≠d) (colour : EdgeColouring 161)
    (symmetric : ∀ x y,colour x y=colour y x) (absence : ¬MonochromaticCycle 41 colour)
    (a b : Cut 161) (firstLeft : a.left.card≤61) (firstRight : a.right.card≤61)
    (secondLeft : b.left.card≤61) (secondRight : b.right.card≤61)
    (firstOuter : a.outside.card=42) (secondOuter : b.outside.card=42)
    (firstL : Independent colour c a.left) (firstR : Independent colour c a.right)
    (secondL : Independent colour d b.left) (secondR : Independent colour d b.right) :
    264≤(a.missing colour c).card+(b.missing colour d).card := by
  classical
  have row1 := b.row_covers a.left
  have row2 := b.row_covers a.right
  have col1 := a.row_covers b.left
  have col2 := a.row_covers b.right
  rw [Finset.inter_comm b.left a.left,Finset.inter_comm b.left a.right] at col1
  rw [Finset.inter_comm b.right a.left,Finset.inter_comm b.right a.right] at col2
  have ac := a.coverage
  have bc := b.coverage
  have sum := a.mass b
  have result := overlap (by omega) (by omega) (by omega) (by omega) (by omega)
    (intersection_bound colour different absence a.left b.left firstL secondL)
    (intersection_bound colour different absence a.left b.right firstL secondR)
    (intersection_bound colour different absence a.right b.left firstR secondL)
    (intersection_bound colour different absence a.right b.right firstR secondR)
  exact result.trans (a.common_cross_edges b colour symmetric different)

#print axioms missing
end Erdos556External.C41ExcessTwoOverlap
