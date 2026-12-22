module
import all Odd47Rows

namespace Erdos556External.Odd47Numbers

export Odd47HeadRows (Paid Fits credit missingCap degreeAfter)

theorem covers {m s t a z : Nat} (lo : 47≤m) (hi : m≤47) (start : 4*m+1≤s)
    (top : s≤4*m+8) (few : t<32) (aLower : degreeAfter m s t+1≤a) (sorted : a≤z)
    (mass : a+z+t=s) : Paid m s t a z ∨ (2*m+1≤a+t ∧ 2*m+1≤z+t ∧ (t<30 → Fits m s t a z)) := by
  have same : m=47 := by omega
  subst m
  exact Odd47HeadRows.extract start top few aLower sorted mass Odd47Rows.head

theorem late_covers {m s t a b : Nat} (lo : 47≤m) (hi : m≤47)
    (later : 4*m+9≤s) (top : s≤8*m+1) (few : t<28)
    (aLower : Odd47LateRows.orderFloor m s≤a) (bLower : Odd47LateRows.orderFloor m s≤b)
    (mass : a+b=s+t) :
    Odd47Ramp.ceiling m a+Odd47Ramp.ceiling m b≤
      Odd47Ramp.ceiling m s+max (Odd47LateRows.credit m t a) (Odd47LateRows.credit m t b) := by
  have same : m=47 := by omega
  subst m
  exact Odd47LateRows.covers (by decide) (by decide) Odd47Rows.credits Odd47Rows.tail later top few aLower bLower mass

end Erdos556External.Odd47Numbers
