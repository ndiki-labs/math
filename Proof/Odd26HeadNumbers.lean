module
import all Odd26HeadRows
namespace Erdos556External.Odd26HeadNumbers
open FiniteBooleanRows
set_option maxRecDepth 32768
set_option maxHeartbeats 7000000

theorem head : Odd26HeadRows.verify 26=true := by
  apply of_slices (width:=10) (by decide)
  intro j hj
  change j<9 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel


export Odd26HeadRows (Paid Fits credit missingCap degreeAfter)

theorem covers {m s t a z : Nat} (lo : 26≤m) (hi : m≤26) (start : 4*m+1≤s)
    (top : s≤4*m+3) (few : t<26) (aLower : degreeAfter m s t+1≤a) (sorted : a≤z)
    (mass : a+z+t=s) : Paid m s t a z ∨ (2*m+1≤a+t ∧ 2*m+1≤z+t ∧ (t<24 → Fits m s t a z)) := by
  have eq : m=26 := by omega
  subst m
  exact Odd26HeadRows.extract start top few aLower sorted mass head

end Erdos556External.Odd26HeadNumbers
