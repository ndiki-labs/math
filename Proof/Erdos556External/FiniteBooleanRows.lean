module
import Lean.Elab.Tactic.Omega

/-! Christian Hissibini, private. Split a finite Boolean check into
kernel-computed ranges. The range index and the local index together
cover every original row, including the last partial range. -/
namespace Erdos556External.FiniteBooleanRows

set_option autoImplicit false

def countBlocks (rows width : Nat) : Nat := (rows+width-1)/width

def slice (rows width : Nat) (check : Nat → Bool) (i : Nat) : Bool :=
  (List.range width).all fun j=>
    let index := width*i+j
    if index<rows then check index else true

theorem of_slices {rows width : Nat} {check : Nat → Bool} (widthPos : 0<width)
    (complete : ∀ i,i<countBlocks rows width → slice rows width check i=true) :
    (List.range rows).all check=true := by
  apply List.all_eq_true.mpr
  intro row member
  have asked := List.mem_range.mp member
  let i := row/width
  let j := row%width
  have legitimate : j<width := Nat.mod_lt row widthPos
  have total : width*i+j=row := Nat.div_add_mod row width
  have count : i<countBlocks rows width := by
    have fits : (i+1)*width≤rows+width-1 := by
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm i width]
      omega
    exact (Nat.le_div_iff_mul_le widthPos).mpr fits
  have block := complete i count
  unfold slice at block
  have found := List.all_eq_true.mp block j (List.mem_range.mpr legitimate)
  dsimp only at found
  rw [total,ite_eq_left asked] at found
  exact found

#print axioms of_slices

end Erdos556External.FiniteBooleanRows
