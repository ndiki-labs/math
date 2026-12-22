module
import all Odd32HeadRows
import all Odd32LateRows
namespace Erdos556External.Odd32Numbers
open FiniteBooleanRows
set_option maxRecDepth 32768
set_option maxHeartbeats 7000000

export Odd32HeadRows (Paid Fits credit missingCap degreeAfter)

private theorem head : Odd32HeadRows.verify 32=true := by
  apply of_slices (width:=12) (by decide)
  intro j hj
  change j<14 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem credits : Odd32LateRows.verifyCredit 32=true := by
  apply of_slices (width:=16) (by decide)
  intro j hj
  change j<45 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 ∨ j=20 ∨ j=21 ∨ j=22 ∨ j=23 ∨ j=24 ∨ j=25 ∨ j=26 ∨ j=27 ∨ j=28 ∨ j=29 ∨ j=30 ∨ j=31 ∨ j=32 ∨ j=33 ∨ j=34 ∨ j=35 ∨ j=36 ∨ j=37 ∨ j=38 ∨ j=39 ∨ j=40 ∨ j=41 ∨ j=42 ∨ j=43 ∨ j=44 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem tail : Odd32LateRows.verifyTail 32=true := by
  apply of_slices (width:=11) (by decide)
  intro j hj
  change j<12 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem covers {m s t a z : Nat} (lo : 32≤m) (hi : m≤32) (start : 4*m+1≤s)
    (top : s≤4*m+6) (few : t<28) (aLower : degreeAfter m s t+1≤a) (sorted : a≤z)
    (mass : a+z+t=s) : Paid m s t a z ∨ (2*m+1≤a+t ∧ 2*m+1≤z+t ∧ (t<26 → Fits m s t a z)) := by
  have eq : m=32 := by omega
  subst m
  exact Odd32HeadRows.extract start top few aLower sorted mass head

theorem late_covers {m s t a b : Nat} (lo : 32≤m) (hi : m≤32)
    (later : 4*m+7≤s) (top : s≤8*m+1) (few : t<Odd32LateRows.links s)
    (aLower : Odd32LateRows.orderFloor m s≤a) (bLower : Odd32LateRows.orderFloor m s≤b)
    (mass : a+b=s+t) :
    Odd32LateRows.Paid m s (Odd32Ramp.minimumDegree m s) t a b := by
  have eq : m=32 := by omega
  subst m
  exact Odd32LateRows.covers (by decide) (by decide) credits tail later top few aLower bLower mass

theorem stock (s : Fin 258) (later : 129≤s.val) :
    (if Odd32LateRows.peakBand s.val then 47 else if Odd32LateRows.higherBand s.val then 46 else if Odd32LateRows.paidBand s.val then 46 else 41)≤Odd32Ramp.minimumDegree 32 s.val ∧
    s.val+(if Odd32LateRows.peakBand s.val then 19 else if Odd32LateRows.higherBand s.val then 19 else if Odd32LateRows.paidBand s.val then 17 else 14)≤4*Odd32Ramp.minimumDegree 32 s.val := by
  have checked : ∀ j : Fin 258,129≤j.val →
      (if Odd32LateRows.peakBand j.val then 47 else if Odd32LateRows.higherBand j.val then 46 else if Odd32LateRows.paidBand j.val then 46 else 41)≤Odd32Ramp.minimumDegree 32 j.val ∧
      j.val+(if Odd32LateRows.peakBand j.val then 19 else if Odd32LateRows.higherBand j.val then 19 else if Odd32LateRows.paidBand j.val then 17 else 14)≤4*Odd32Ramp.minimumDegree 32 j.val := by
    decide +kernel
  exact checked s later

#print axioms stock
#print axioms covers
#print axioms late_covers
end Erdos556External.Odd32Numbers
