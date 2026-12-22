module
import all Odd46HeadRows
import all Odd46LateRows
namespace Erdos556External.Odd46Numbers
open FiniteBooleanRows
set_option maxRecDepth 32768
set_option maxHeartbeats 7000000

export Odd46HeadRows (Paid Fits credit missingCap degreeAfter)

private theorem head : Odd46HeadRows.verify 46=true := by
  apply of_slices (width:=16) (by decide)
  intro j hj
  change j<15 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel


private theorem credits : Odd46LateRows.verifyCredit 46=true := by
  apply of_slices (width:=15) (by decide)
  intro j hj
  change j<54 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 ∨ j=20 ∨ j=21 ∨ j=22 ∨ j=23 ∨ j=24 ∨ j=25 ∨ j=26 ∨ j=27 ∨ j=28 ∨ j=29 ∨ j=30 ∨ j=31 ∨ j=32 ∨ j=33 ∨ j=34 ∨ j=35 ∨ j=36 ∨ j=37 ∨ j=38 ∨ j=39 ∨ j=40 ∨ j=41 ∨ j=42 ∨ j=43 ∨ j=44 ∨ j=45 ∨ j=46 ∨ j=47 ∨ j=48 ∨ j=49 ∨ j=50 ∨ j=51 ∨ j=52 ∨ j=53 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem tail : Odd46LateRows.verifyTail 46=true := by
  apply of_slices (width:=12) (by decide)
  intro j hj
  change j<15 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem covers {m s t a z : Nat} (lo : 46≤m) (hi : m≤46) (start : 4*m+1≤s)
    (top : s≤4*m+8) (few : t<29) (aLower : degreeAfter m s t+1≤a) (sorted : a≤z)
    (mass : a+z+t=s) : Paid m s t a z ∨ (2*m+1≤a+t ∧ 2*m+1≤z+t ∧ (t<27 → Fits m s t a z)) := by
  have eq : m=46 := by omega
  subst m
  exact Odd46HeadRows.extract start top few aLower sorted mass head

theorem late_covers {m s t a b : Nat} (lo : 46≤m) (hi : m≤46)
    (later : 4*m+9≤s) (top : s≤8*m+1) (few : t<27)
    (aLower : Odd46LateRows.orderFloor m s≤a) (bLower : Odd46LateRows.orderFloor m s≤b)
    (mass : a+b=s+t) :
    Odd46Ramp.ceiling m a+Odd46Ramp.ceiling m b≤
      Odd46Ramp.ceiling m s+max (Odd46LateRows.credit m t a) (Odd46LateRows.credit m t b) := by
  have eq : m=46 := by omega
  subst m
  exact Odd46LateRows.covers (by decide) (by decide) credits tail later top few aLower bLower mass

#print axioms covers
#print axioms late_covers
end Erdos556External.Odd46Numbers
