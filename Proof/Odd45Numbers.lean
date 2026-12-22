module
import all Odd45Rows

namespace Erdos556External.Odd45Numbers

export Odd45HeadRows (Paid Fits credit missingCap degreeAfter)

theorem covers {m s t a z : Nat} (lo : 45≤m) (hi : m≤45) (start : 4*m+1≤s)
    (top : s≤4*m+8) (few : t<32) (aLower : degreeAfter m s t+1≤a) (sorted : a≤z)
    (mass : a+z+t=s) : Paid m s t a z ∨ (2*m+1≤a+t ∧ 2*m+1≤z+t ∧ (t<30 → Fits m s t a z)) := by
  have same : m=45 := by omega
  subst m
  exact Odd45HeadRows.extract start top few aLower sorted mass Odd45Rows.head

theorem late_covers {m s t a b : Nat} (lo : 45≤m) (hi : m≤45)
    (later : 4*m+9≤s) (top : s≤8*m+1) (few : t<27)
    (aLower : Odd45LateRows.orderFloor m s≤a) (bLower : Odd45LateRows.orderFloor m s≤b)
    (mass : a+b=s+t) :
    Odd45Ramp.ceiling m a+Odd45Ramp.ceiling m b≤
      Odd45Ramp.ceiling m s+max (Odd45LateRows.credit m t a) (Odd45LateRows.credit m t b) := by
  have same : m=45 := by omega
  subst m
  exact Odd45LateRows.covers (by decide) (by decide) Odd45Rows.credits Odd45Rows.tail later top few aLower bLower mass

end Erdos556External.Odd45Numbers
