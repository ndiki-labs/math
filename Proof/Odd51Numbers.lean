module
import all Odd51Rows51
import all Odd51Rows52

namespace Erdos556External.Odd51Numbers

export Odd51HeadRows (Paid Fits credit missingCap degreeAfter)

theorem covers {m s t a z : Nat} (lo : 51≤m) (hi : m≤52) (start : 4*m+1≤s)
    (top : s≤4*m+8) (few : t<32) (aLower : degreeAfter m s t+1≤a) (sorted : a≤z)
    (mass : a+z+t=s) : Paid m s t a z ∨ (2*m+1≤a+t ∧ 2*m+1≤z+t ∧ (t<30 → Fits m s t a z)) := by
  rcases (show m=51 ∨ m=52 by omega) with rfl|rfl
  · exact Odd51HeadRows.extract start top few aLower sorted mass Odd51Rows51.head
  exact Odd51HeadRows.extract start top few aLower sorted mass Odd51Rows52.head

theorem late_covers {m s t a b : Nat} (lo : 51≤m) (hi : m≤52)
    (later : 4*m+9≤s) (top : s≤8*m+1) (few : t<30)
    (aLower : Odd51LateRows.orderFloor m s≤a) (bLower : Odd51LateRows.orderFloor m s≤b)
    (mass : a+b=s+t) :
    Odd51Ramp.ceiling m a+Odd51Ramp.ceiling m b≤
      Odd51Ramp.ceiling m s+max (Odd51LateRows.credit m t a) (Odd51LateRows.credit m t b) := by
  rcases (show m=51 ∨ m=52 by omega) with rfl|rfl
  · exact Odd51LateRows.covers (by decide) (by decide) Odd51Rows51.credits Odd51Rows51.tail later top few aLower bLower mass
  exact Odd51LateRows.covers (by decide) (by decide) Odd51Rows52.credits Odd51Rows52.tail later top few aLower bLower mass

end Erdos556External.Odd51Numbers
