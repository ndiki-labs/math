module
import Lean.Elab.Tactic.Omega

/-! Christian Hissibini, private. Keep the integer number of disjoint
four-vertex windows when the adapted odd ramp has offset fifteen. -/
namespace Erdos556External.ThreeSegmentIntegerContact

set_option autoImplicit false

theorem bound {p q A : Nat} (long : 41≤p) (detour : 7≤q)
    (room : 3*q+6≤p) (contacts : ((q+1)/4)*A≤p+q+1) :
    A+3*q≤p+15 := by
  by_cases early : q≤10
  · have groups : (q+1)/4=2 := by omega
    rw [groups] at contacts
    omega
  let c := (q+1)/4
  let r := p-(3*q+6)
  have order : p=3*q+6+r := by dsimp only [r];omega
  have group : 3≤c := by dsimp only [c];omega
  have size : q≤4*c+2 := by dsimp only [c];omega
  apply Nat.le_of_not_gt
  intro fail
  have raw : 22+r≤A := by omega
  have cost := Nat.mul_le_mul_left c raw
  change c*A≤p+q+1 at contacts
  rw [Nat.mul_add,Nat.mul_comm c 22] at cost
  have atLeast := Nat.mul_le_mul_right r (show 1≤c by omega)
  rw [Nat.one_mul] at atLeast
  omega

#print axioms bound

end Erdos556External.ThreeSegmentIntegerContact
