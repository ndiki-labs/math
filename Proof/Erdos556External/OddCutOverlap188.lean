module
import all Erdos556External.OddCutGeometry188

/-! Christian Hissibini, private. The integer inequality is reused from
r85's r77 adjunct and is fed by the four margins of the actual two cuts. -/
namespace Erdos556External.OddCutOverlap188

open Erdos556 OddCutGeometry188
set_option autoImplicit false

private theorem overlapInt (x y z w bound : Int)
    (order : y ≤ x) (positive : 0 ≤ bound) (_hx : 0 ≤ x) (hy : 0 ≤ y)
    (_hz : 0 ≤ z) (hw : 0 ≤ w)
    (top : 2*bound ≤ x+y) (bottom : bound ≤ z+w)
    (rightSide : bound ≤ y+w) (total : 4*bound ≤ x+y+z+w) :
    bound*bound ≤ x*w+y*z := by
  let d := z+w
  have hbottom : bound ≤ d := bottom
  have hmain : x*w+y*z = y*d+(x-y)*w := by
    simp only [d, Int.mul_add, Int.sub_mul]
    omega
  have hxy : 0 ≤ x-y := by omega
  rw [hmain]
  by_cases big : bound ≤ y
  · have h1 := Int.mul_le_mul_of_nonneg_right big (by omega : 0 ≤ d)
    have h2 := Int.mul_le_mul_of_nonneg_left hbottom positive
    have h3 := Int.mul_nonneg hxy hw
    omega
  · have hlow := Int.mul_le_mul_of_nonneg_left (show bound-y ≤ w by omega) hxy
    by_cases small : 2*y ≤ bound
    · have hm := Int.mul_le_mul_of_nonneg_right
          (show 2*(bound-y) ≤ x-y by omega) (show 0 ≤ bound-y by omega)
      have hd := Int.mul_le_mul_of_nonneg_left hbottom hy
      have hproduct := Int.mul_nonneg (show 0 ≤ bound-y by omega) (show 0 ≤ bound-2*y by omega)
      simp only [Int.mul_assoc, Int.mul_sub, Int.sub_mul] at hlow hm hproduct
      rw [Int.mul_left_comm bound 2 y, Int.mul_left_comm y 2 y] at hproduct
      simp only [Int.mul_comm y bound] at hd hm hlow hproduct
      simp only [Int.sub_mul]
      omega
    · have hsum : 4*bound-d-2*y ≤ x-y := by dsimp [d]; omega
      have hm := Int.mul_le_mul_of_nonneg_right hsum (show 0 ≤ bound-y by omega)
      have hd := Int.mul_le_mul_of_nonneg_left hbottom (show 0 ≤ 2*y-bound by omega)
      have hp := Int.mul_nonneg (show 0 ≤ bound-y by omega) (show 0 ≤ bound-y by omega)
      simp only [Int.mul_assoc, Int.mul_sub, Int.sub_mul] at hlow hm hd hp
      simp only [Int.mul_comm d bound, Int.mul_comm d y, Int.mul_comm y bound] at hm
      simp only [Int.mul_comm y bound] at hd hp hlow
      simp only [Int.sub_mul]
      omega

private theorem ordered (x y z w bound : Nat) (order : y ≤ x)
    (top : 2*bound ≤ x+y) (bottom : bound ≤ z+w)
    (rightSide : bound ≤ y+w) (total : 4*bound ≤ x+y+z+w) :
    bound*bound ≤ x*w+y*z := by
  have casted := overlapInt (x : Int) (y : Int) (z : Int) (w : Int)
    (bound : Int) (by exact_mod_cast order) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by exact_mod_cast top) (by exact_mod_cast bottom)
    (by exact_mod_cast rightSide) (by exact_mod_cast total)
  exact_mod_cast casted

private theorem strongest_row (x y z w bound : Nat) (order : z+w ≤ x+y)
    (bottom : bound ≤ z+w) (leftSide : bound ≤ x+z)
    (rightSide : bound ≤ y+w) (total : 4*bound ≤ x+y+z+w) :
    bound*bound ≤ x*w+y*z := by
  have top : 2*bound ≤ x+y := by omega
  by_cases first : y ≤ x
  · exact ordered x y z w bound first top bottom rightSide total
  have reflected := ordered y x w z bound (by omega) (by omega) (by omega) leftSide (by omega)
  omega

theorem from_margins (x y z w bound : Nat)
    (firstRow : bound ≤ x+y) (secondRow : bound ≤ z+w)
    (firstCol : bound ≤ x+z) (secondCol : bound ≤ y+w)
    (total : 4*bound ≤ x+y+z+w) : bound*bound ≤ x*w+y*z := by
  by_cases top : z+w ≤ x+y
  · exact strongest_row x y z w bound top secondRow firstCol secondCol total
  have reflected := strongest_row z w x y bound (by omega) firstRow (by omega) (by omega) (by omega)
  rw [Nat.mul_comm z y, Nat.mul_comm w x] at reflected
  omega

theorem actual_missing_lower {m : Nat} (first second : Cut (8*m+1))
    (colour : EdgeColouring (8*m+1)) (symmetric : ∀ x y, colour x y = colour y x)
    {c d : Fin 3} (different : c ≠ d)
    (firstLeft : first.left.card ≤ 3*m+1) (firstRight : first.right.card ≤ 3*m+1)
    (secondLeft : second.left.card ≤ 3*m+1) (secondRight : second.right.card ≤ 3*m+1)
    (firstOuter : 2*m ≤ first.outside.card) (secondOuter : 2*m ≤ second.outside.card) :
    (5*m-first.outside.card-second.outside.card)^2 ≤
      (first.missing colour c).card + (second.missing colour d).card := by
  classical
  let bound := 5*m-first.outside.card-second.outside.card
  let x := (first.left ∩ second.left).card
  let y := (first.left ∩ second.right).card
  let z := (first.right ∩ second.left).card
  let w := (first.right ∩ second.right).card
  have row1 := second.row_covers first.left
  have row2 := second.row_covers first.right
  have col1 := first.row_covers second.left
  have col2 := first.row_covers second.right
  rw [Finset.inter_comm second.left first.left, Finset.inter_comm second.left first.right] at col1
  rw [Finset.inter_comm second.right first.left, Finset.inter_comm second.right first.right] at col2
  have firstCoverage := first.coverage
  have secondCoverage := second.coverage
  have cells := first.mass second
  have lower := from_margins x y z w bound
    (by dsimp only [x, y, bound]; omega) (by dsimp only [z, w, bound]; omega)
    (by dsimp only [x, z, bound]; omega) (by dsimp only [y, w, bound]; omega)
    (by dsimp only [x, y, z, w, bound]; omega)
  rw [pow_two]
  exact lower.trans (first.common_cross_edges second colour symmetric different)

#print axioms from_margins
#print axioms actual_missing_lower

end Erdos556External.OddCutOverlap188
