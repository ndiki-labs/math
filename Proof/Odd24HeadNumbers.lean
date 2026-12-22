module
import all Odd24HeadRows
namespace Erdos556External.Odd24HeadNumbers
open FiniteBooleanRows
set_option maxRecDepth 32768
set_option maxHeartbeats 7000000

theorem head : Odd24HeadRows.verify 24=true := by
  apply of_slices (width:=10) (by decide)
  intro j hj
  change j<9 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel


export Odd24HeadRows (Paid Fits credit missingCap degreeAfter shoreFloor)

theorem covers {m s t a z : Nat} (lo : 24≤m) (hi : m≤24) (start : 4*m+1≤s)
    (top : s≤4*m+3) (few : t<22) (aLower : degreeAfter m s t+1≤a) (sorted : a≤z)
    (mass : a+z+t=s) : Paid m s t a z ∨ (shoreFloor m s t≤a+t ∧ shoreFloor m s t≤z+t ∧ (t<20 → Fits m s t a z)) := by
  have eq : m=24 := by omega
  subst m
  exact Odd24HeadRows.extract start top few aLower sorted mass head

end Erdos556External.Odd24HeadNumbers
