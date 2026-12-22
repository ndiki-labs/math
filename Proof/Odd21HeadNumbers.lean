module
import all Odd21HeadRows
namespace Erdos556External.Odd21HeadNumbers
open FiniteBooleanRows
set_option maxRecDepth 32768
set_option maxHeartbeats 7000000

theorem head : Odd21HeadRows.verify 21=true := by
  apply of_slices (width:=10) (by decide)
  intro j hj
  change j<6 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel


export Odd21HeadRows (Paid Fits credit missingCap degreeAfter shoreFloor headLimit headLimit_le)

theorem covers {m s t a z : Nat} (lo : 21≤m) (hi : m≤21) (start : 4*m+1≤s)
    (top : s≤4*m+2) (few : t<18) (aLower : degreeAfter m s t+1≤a) (sorted : a≤z)
    (mass : a+z+t=s) : Paid m s t a z ∨ (shoreFloor m s t≤a+t ∧ shoreFloor m s t≤z+t ∧ (t<headLimit m s → Fits m s t a z)) := by
  have eq : m=21 := by omega
  subst m
  exact Odd21HeadRows.extract start top few aLower sorted mass head

end Erdos556External.Odd21HeadNumbers
