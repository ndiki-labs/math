module
import all Odd38HeadRows
import all Odd38LateRows
namespace Erdos556External.Odd38Numbers
open FiniteBooleanRows
set_option maxRecDepth 32768
set_option maxHeartbeats 7000000

export Odd38HeadRows (Paid Fits credit missingCap degreeAfter)

private theorem head : Odd38HeadRows.verify 38=true := by
  apply of_slices (width:=12) (by decide)
  intro j hj
  change j<14 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem credits : Odd38LateRows.verifyCredit 38=true := by
  apply of_slices (width:=16) (by decide)
  intro j hj
  change j<32 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 ∨ j=20 ∨ j=21 ∨ j=22 ∨ j=23 ∨ j=24 ∨ j=25 ∨ j=26 ∨ j=27 ∨ j=28 ∨ j=29 ∨ j=30 ∨ j=31 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem tail : Odd38LateRows.verifyTail 38=true := by
  apply of_slices (width:=12) (by decide)
  intro j hj
  change j<13 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem covers {m s t a z : Nat} (lo : 38≤m) (hi : m≤38) (start : 4*m+1≤s)
    (top : s≤4*m+6) (few : t<28) (aLower : degreeAfter m s t+1≤a) (sorted : a≤z)
    (mass : a+z+t=s) : Paid m s t a z ∨ (2*m+1≤a+t ∧ 2*m+1≤z+t ∧ (t<26 → Fits m s t a z)) := by
  have eq : m=38 := by omega
  subst m
  exact Odd38HeadRows.extract start top few aLower sorted mass head

theorem late_covers {m s t a b : Nat} (lo : 38≤m) (hi : m≤38)
    (later : 4*m+7≤s) (top : s≤8*m+1) (few : t<Odd38LateRows.links s)
    (aLower : Odd38LateRows.orderFloor m s≤a) (bLower : Odd38LateRows.orderFloor m s≤b)
    (mass : a+b=s+t) :
    OddPaidCuts.Paid (2*m+1) (Odd38Ramp.ceiling m) s (Odd38Ramp.minimumDegree m s) t a b := by
  have eq : m=38 := by omega
  subst m
  exact Odd38LateRows.covers (by decide) (by decide) credits tail later top few aLower bLower mass

theorem stock (s : Fin 306) (later : 153≤s.val) :
    (if Odd38LateRows.paidBand s.val then 55 else 47)≤Odd38Ramp.minimumDegree 38 s.val ∧
    s.val+(if Odd38LateRows.paidBand s.val then 23 else 19)≤4*Odd38Ramp.minimumDegree 38 s.val := by
  have checked : ∀ j : Fin 306,153≤j.val →
      (if Odd38LateRows.paidBand j.val then 55 else 47)≤Odd38Ramp.minimumDegree 38 j.val ∧
      j.val+(if Odd38LateRows.paidBand j.val then 23 else 19)≤4*Odd38Ramp.minimumDegree 38 j.val := by
    decide +kernel
  exact checked s later

#print axioms stock
#print axioms covers
#print axioms late_covers
end Erdos556External.Odd38Numbers
