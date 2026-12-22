module
import all Odd48HeadRows
import all Odd48LateRows
namespace Erdos556External.Odd48Numbers
open FiniteBooleanRows
set_option maxRecDepth 32768
set_option maxHeartbeats 7000000

export Odd48HeadRows (Paid Fits credit missingCap degreeAfter)

private theorem head : Odd48HeadRows.verify 48=true := by
  apply of_slices (width:=16) (by decide)
  intro j hj
  change j<15 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel


private theorem credits : Odd48LateRows.verifyCredit 48=true := by
  apply of_slices (width:=21) (by decide)
  intro j hj
  change j<27 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 ∨ j=20 ∨ j=21 ∨ j=22 ∨ j=23 ∨ j=24 ∨ j=25 ∨ j=26 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem tail : Odd48LateRows.verifyTail 48=true := by
  apply of_slices (width:=12) (by decide)
  intro j hj
  change j<16 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem covers {m s t a z : Nat} (lo : 48≤m) (hi : m≤48) (start : 4*m+1≤s)
    (top : s≤4*m+8) (few : t<29) (aLower : degreeAfter m s t+1≤a) (sorted : a≤z)
    (mass : a+z+t=s) : Paid m s t a z ∨ (2*m+1≤a+t ∧ 2*m+1≤z+t ∧ (t<27 → Fits m s t a z)) := by
  have eq : m=48 := by omega
  subst m
  exact Odd48HeadRows.extract start top few aLower sorted mass head

theorem late_covers {m s t a b : Nat} (lo : 48≤m) (hi : m≤48)
    (later : 4*m+9≤s) (top : s≤8*m+1) (few : t<27)
    (aLower : Odd48LateRows.orderFloor m s≤a) (bLower : Odd48LateRows.orderFloor m s≤b)
    (mass : a+b=s+t) :
    Odd48Ramp.ceiling m a+Odd48Ramp.ceiling m b≤
      Odd48Ramp.ceiling m s+max (Odd48LateRows.credit m t a) (Odd48LateRows.credit m t b) := by
  have eq : m=48 := by omega
  subst m
  exact Odd48LateRows.covers (by decide) (by decide) credits tail later top few aLower bLower mass

#print axioms covers
#print axioms late_covers
end Erdos556External.Odd48Numbers
