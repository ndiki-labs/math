module
import all Odd35HeadRows
import all Odd35LateRows
namespace Erdos556External.Odd35Numbers
open FiniteBooleanRows
set_option maxRecDepth 32768
set_option maxHeartbeats 7000000

export Odd35HeadRows (Paid Fits credit missingCap degreeAfter)

private theorem head : Odd35HeadRows.verify 35=true := by
  apply of_slices (width:=12) (by decide)
  intro j hj
  change j<14 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem credits : Odd35LateRows.verifyCredit 35=true := by
  apply of_slices (width:=16) (by decide)
  intro j hj
  change j<37 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 ∨ j=20 ∨ j=21 ∨ j=22 ∨ j=23 ∨ j=24 ∨ j=25 ∨ j=26 ∨ j=27 ∨ j=28 ∨ j=29 ∨ j=30 ∨ j=31 ∨ j=32 ∨ j=33 ∨ j=34 ∨ j=35 ∨ j=36 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem tail : Odd35LateRows.verifyTail 35=true := by
  apply of_slices (width:=12) (by decide)
  intro j hj
  change j<12 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem covers {m s t a z : Nat} (lo : 35≤m) (hi : m≤35) (start : 4*m+1≤s)
    (top : s≤4*m+6) (few : t<28) (aLower : degreeAfter m s t+1≤a) (sorted : a≤z)
    (mass : a+z+t=s) : Paid m s t a z ∨ (2*m+1≤a+t ∧ 2*m+1≤z+t ∧ (t<26 → Fits m s t a z)) := by
  have eq : m=35 := by omega
  subst m
  exact Odd35HeadRows.extract start top few aLower sorted mass head

theorem late_covers {m s t a b : Nat} (lo : 35≤m) (hi : m≤35)
    (later : 4*m+7≤s) (top : s≤8*m+1) (few : t<Odd35LateRows.links s)
    (aLower : Odd35LateRows.orderFloor m s≤a) (bLower : Odd35LateRows.orderFloor m s≤b)
    (mass : a+b=s+t) :
    OddPaidCuts.Paid (2*m+1) (Odd35Ramp.ceiling m) s (Odd35Ramp.minimumDegree m s) t a b := by
  have eq : m=35 := by omega
  subst m
  exact Odd35LateRows.covers (by decide) (by decide) credits tail later top few aLower bLower mass

theorem stock (s : Fin 282) (later : 141≤s.val) :
    (if Odd35LateRows.peakBand s.val then 55 else if Odd35LateRows.paidBand s.val then 53 else 44)≤Odd35Ramp.minimumDegree 35 s.val ∧
    s.val+(if Odd35LateRows.peakBand s.val then 34 else if Odd35LateRows.paidBand s.val then 23 else 16)≤4*Odd35Ramp.minimumDegree 35 s.val := by
  have checked : ∀ j : Fin 282,141≤j.val →
      (if Odd35LateRows.peakBand j.val then 55 else if Odd35LateRows.paidBand j.val then 53 else 44)≤Odd35Ramp.minimumDegree 35 j.val ∧
      j.val+(if Odd35LateRows.peakBand j.val then 34 else if Odd35LateRows.paidBand j.val then 23 else 16)≤4*Odd35Ramp.minimumDegree 35 j.val := by
    decide +kernel
  exact checked s later

#print axioms stock
#print axioms covers
#print axioms late_covers
end Erdos556External.Odd35Numbers
