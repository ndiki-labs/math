module
import all Erdos556External.ThreeSegmentIntegerContact

/-! Christian Hissibini, private. With surplus eleven the exact
integer contact test needs five common neighbours only at q=10.
All other long detours have the six-neighbour margin. -/
namespace Erdos556External.OddLowDetourNumerics

set_option autoImplicit false

theorem contact_window {p q A : Nat} (long : 7≤q) (room : 3*q+6≤p)
    (contacts : ((q+1)/4)*A≤p+q+1) : A+3*q≤p+(if q=10 then 17 else 15) := by
  by_cases small : q≤10
  · have groups : (q+1)/4=2 := by omega
    rw [groups] at contacts
    by_cases ten : q=10
    · rw [ite_eq_left ten]
      omega
    rw [ite_eq_right ten]
    omega
  rw [ite_eq_right (by omega : q≠10)]
  by_cases eleven : q=11
  · subst q
    change 3*A≤p+11+1 at contacts
    omega
  exact ThreeSegmentIntegerContact.bound (by omega) long room contacts

theorem witnesses {b n p q δ : Nat} (offset : 11≤b)
    (path : p≤n) (long : 7≤q) (room : 3*q+6≤p)
    (margin : n+4*b≤4*δ+15) (balance : 7*p+180<3*n+36*b) :
    ∃ a,4≤a ∧ a≤6 ∧ 3*(a-1)+3*q+(p+q+1)/((q+1)/4)+n<4*δ+p+2 ∧
      a*((p+5)/2)/2+a*((q+2)/2)+n<a*δ+p+q+2 := by
  let A := (p+q+1)/((q+1)/4)
  have count : ((q+1)/4)*A≤p+q+1 := by
    dsimp only [A]
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have bound := contact_window long room count
  by_cases ten : q=10
  · refine ⟨5,by decide,by decide,?_,?_⟩
    · rw [ite_eq_left ten] at bound
      change 3*(5-1)+3*q+A+n<4*δ+p+2
      omega
    rw [ten]
    omega
  refine ⟨6,by decide,by decide,?_,?_⟩
  · rw [ite_eq_right ten] at bound
    change 3*(6-1)+3*q+A+n<4*δ+p+2
    omega
  omega

#print axioms contact_window
#print axioms witnesses

end Erdos556External.OddLowDetourNumerics
