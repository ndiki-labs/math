module
import all Odd39HeadRows
import all Odd39LateRows
namespace Erdos556External.Odd39Numbers
open FiniteBooleanRows
set_option maxRecDepth 32768
set_option maxHeartbeats 7000000

export Odd39HeadRows (Paid Fits credit missingCap degreeAfter)

private theorem head : Odd39HeadRows.verify 39=true := by
  apply of_slices (width:=12) (by decide)
  intro j hj
  change j<14 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem credits : Odd39LateRows.verifyCredit 39=true := by
  apply of_slices (width:=16) (by decide)
  intro j hj
  change j<32 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 ∨ j=20 ∨ j=21 ∨ j=22 ∨ j=23 ∨ j=24 ∨ j=25 ∨ j=26 ∨ j=27 ∨ j=28 ∨ j=29 ∨ j=30 ∨ j=31 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem tail : Odd39LateRows.verifyTail 39=true := by
  apply of_slices (width:=12) (by decide)
  intro j hj
  change j<13 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem covers {m s t a z : Nat} (lo : 39≤m) (hi : m≤39) (start : 4*m+1≤s)
    (top : s≤4*m+6) (few : t<28) (aLower : degreeAfter m s t+1≤a) (sorted : a≤z)
    (mass : a+z+t=s) : Paid m s t a z ∨ (2*m+1≤a+t ∧ 2*m+1≤z+t ∧ (t<26 → Fits m s t a z)) := by
  have eq : m=39 := by omega
  subst m
  exact Odd39HeadRows.extract start top few aLower sorted mass head

theorem late_covers {m s t a b : Nat} (lo : 39≤m) (hi : m≤39)
    (later : 4*m+7≤s) (top : s≤8*m+1) (few : t<26)
    (aLower : Odd39LateRows.orderFloor m s≤a) (bLower : Odd39LateRows.orderFloor m s≤b)
    (mass : a+b=s+t) :
    OddPaidCuts.Paid (2*m+1) (Odd39Ramp.ceiling m) s (Odd39Ramp.minimumDegree m s) t a b := by
  have eq : m=39 := by omega
  subst m
  exact Odd39LateRows.covers (by decide) (by decide) credits tail later top few aLower bLower mass

#print axioms covers
#print axioms late_covers
end Erdos556External.Odd39Numbers
