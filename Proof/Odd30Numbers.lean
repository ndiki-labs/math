module
import all Odd30HeadRows
import all Odd30LateRows
namespace Erdos556External.Odd30Numbers
open FiniteBooleanRows
set_option maxRecDepth 32768
set_option maxHeartbeats 7000000

export Odd30HeadRows (Paid Fits credit missingCap degreeAfter)

private theorem head : Odd30HeadRows.verify 30=true := by
  apply of_slices (width:=10) (by decide)
  intro j hj
  change j<14 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem credits : Odd30LateRows.verifyCredit 30=true := by
  apply of_slices (width:=15) (by decide)
  intro j hj
  change j<55 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 ∨ j=20 ∨ j=21 ∨ j=22 ∨ j=23 ∨ j=24 ∨ j=25 ∨ j=26 ∨ j=27 ∨ j=28 ∨ j=29 ∨ j=30 ∨ j=31 ∨ j=32 ∨ j=33 ∨ j=34 ∨ j=35 ∨ j=36 ∨ j=37 ∨ j=38 ∨ j=39 ∨ j=40 ∨ j=41 ∨ j=42 ∨ j=43 ∨ j=44 ∨ j=45 ∨ j=46 ∨ j=47 ∨ j=48 ∨ j=49 ∨ j=50 ∨ j=51 ∨ j=52 ∨ j=53 ∨ j=54 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem tail : Odd30LateRows.verifyTail 30=true := by
  apply of_slices (width:=11) (by decide)
  intro j hj
  change j<11 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem covers {m s t a z : Nat} (lo : 30≤m) (hi : m≤30) (start : 4*m+1≤s)
    (top : s≤4*m+5) (few : t<28) (aLower : degreeAfter m s t+1≤a) (sorted : a≤z)
    (mass : a+z+t=s) : Paid m s t a z ∨ (2*m+1≤a+t ∧ 2*m+1≤z+t ∧ (t<26 → Fits m s t a z)) := by
  have eq : m=30 := by omega
  subst m
  exact Odd30HeadRows.extract start top few aLower sorted mass head

theorem late_covers {m s t a b : Nat} (lo : 30≤m) (hi : m≤30)
    (later : 4*m+6≤s) (top : s≤8*m+1) (few : t<Odd30LateRows.links s)
    (aLower : Odd30LateRows.orderFloor m s≤a) (bLower : Odd30LateRows.orderFloor m s≤b)
    (mass : a+b=s+t) :
    Odd30LateRows.Paid m s (Odd30Ramp.minimumDegree m s) t a b := by
  have eq : m=30 := by omega
  subst m
  exact Odd30LateRows.covers (by decide) (by decide) credits tail later top few aLower bLower mass

theorem stock (s : Fin 242) (later : 121≤s.val) :
    37≤Odd30Ramp.minimumDegree 30 s.val ∧ s.val+13≤4*Odd30Ramp.minimumDegree 30 s.val := by
  have checked : ∀ j : Fin 242,121≤j.val →
      37≤Odd30Ramp.minimumDegree 30 j.val ∧ j.val+13≤4*Odd30Ramp.minimumDegree 30 j.val := by
    decide +kernel
  exact checked s later

#print axioms stock
#print axioms covers
#print axioms late_covers
end Erdos556External.Odd30Numbers
