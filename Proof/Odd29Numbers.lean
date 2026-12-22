module
import all Odd29HeadRows
import all Odd29LateRows
namespace Erdos556External.Odd29Numbers
open FiniteBooleanRows
set_option maxRecDepth 32768
set_option maxHeartbeats 7000000

export Odd29HeadRows (Paid Fits credit missingCap degreeAfter)

private theorem head : Odd29HeadRows.verify 29=true := by
  apply of_slices (width:=10) (by decide)
  intro j hj
  change j<9 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem credits : Odd29LateRows.verifyCredit 29=true := by
  apply of_slices (width:=15) (by decide)
  intro j hj
  change j<64 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 ∨ j=20 ∨ j=21 ∨ j=22 ∨ j=23 ∨ j=24 ∨ j=25 ∨ j=26 ∨ j=27 ∨ j=28 ∨ j=29 ∨ j=30 ∨ j=31 ∨ j=32 ∨ j=33 ∨ j=34 ∨ j=35 ∨ j=36 ∨ j=37 ∨ j=38 ∨ j=39 ∨ j=40 ∨ j=41 ∨ j=42 ∨ j=43 ∨ j=44 ∨ j=45 ∨ j=46 ∨ j=47 ∨ j=48 ∨ j=49 ∨ j=50 ∨ j=51 ∨ j=52 ∨ j=53 ∨ j=54 ∨ j=55 ∨ j=56 ∨ j=57 ∨ j=58 ∨ j=59 ∨ j=60 ∨ j=61 ∨ j=62 ∨ j=63 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem tail : Odd29LateRows.verifyTail 29=true := by
  apply of_slices (width:=11) (by decide)
  intro j hj
  change j<11 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem covers {m s t a z : Nat} (lo : 29≤m) (hi : m≤29) (start : 4*m+1≤s)
    (top : s≤4*m+3) (few : t<28) (aLower : degreeAfter m s t+1≤a) (sorted : a≤z)
    (mass : a+z+t=s) : Paid m s t a z ∨ (2*m+1≤a+t ∧ 2*m+1≤z+t ∧ (t<26 → Fits m s t a z)) := by
  have eq : m=29 := by omega
  subst m
  exact Odd29HeadRows.extract start top few aLower sorted mass head

theorem late_covers {m s t a b : Nat} (lo : 29≤m) (hi : m≤29)
    (later : 4*m+4≤s) (top : s≤8*m+1) (few : t<Odd29LateRows.links s)
    (aLower : Odd29LateRows.orderFloor m s≤a) (bLower : Odd29LateRows.orderFloor m s≤b)
    (mass : a+b=s+t) :
    Odd29LateRows.Paid m s (Odd29Ramp.minimumDegree m s) t a b := by
  have eq : m=29 := by omega
  subst m
  exact Odd29LateRows.covers (by decide) (by decide) credits tail later top few aLower bLower mass

theorem stock (s : Fin 234) (later : 117≤s.val) :
    36≤Odd29Ramp.minimumDegree 29 s.val ∧ s.val+12≤4*Odd29Ramp.minimumDegree 29 s.val := by
  have checked : ∀ j : Fin 234,117≤j.val →
      36≤Odd29Ramp.minimumDegree 29 j.val ∧ j.val+12≤4*Odd29Ramp.minimumDegree 29 j.val := by
    decide +kernel
  exact checked s later

#print axioms stock
#print axioms covers
#print axioms late_covers
end Erdos556External.Odd29Numbers
