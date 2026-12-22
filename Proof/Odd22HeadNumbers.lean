module
import all Odd22HeadRows
namespace Erdos556External.Odd22HeadNumbers
open FiniteBooleanRows
set_option maxRecDepth 32768
set_option maxHeartbeats 7000000

theorem head : Odd22HeadRows.verify 22=true := by
  apply of_slices (width:=10) (by decide)
  intro j hj
  change j<9 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel


export Odd22HeadRows (Paid Fits credit missingCap degreeAfter shoreFloor headLimit headLimit_le)

theorem covers {m s t a z : Nat} (lo : 22≤m) (hi : m≤22) (start : 4*m+1≤s)
    (top : s≤4*m+3) (few : t<18) (aLower : degreeAfter m s t+1≤a) (sorted : a≤z)
    (mass : a+z+t=s) : Paid m s t a z ∨ (shoreFloor m s t≤a+t ∧ shoreFloor m s t≤z+t ∧ (t<headLimit m s → Fits m s t a z)) := by
  have eq : m=22 := by omega
  subst m
  exact Odd22HeadRows.extract start top few aLower sorted mass head

end Erdos556External.Odd22HeadNumbers
