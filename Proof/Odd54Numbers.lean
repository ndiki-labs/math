module
import all Odd54Rows54
import all Odd54Rows55
import all Odd54Rows56
import all Odd54Rows57

namespace Erdos556External.Odd54Numbers

export Odd54HeadRows (Paid Fits credit missingCap degreeAfter)

theorem covers {m s t a z : Nat} (lo : 54≤m) (hi : m≤57) (start : 4*m+1≤s)
    (top : s≤4*m+7) (few : t<32) (aLower : degreeAfter m s t+1≤a) (sorted : a≤z)
    (mass : a+z+t=s) : Paid m s t a z ∨ (2*m+1≤a+t ∧ 2*m+1≤z+t ∧ (t<30 → Fits m s t a z)) := by
  have cases : m=54 ∨ m=55 ∨ m=56 ∨ m=57 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact Odd54HeadRows.extract start top few aLower sorted mass Odd54Rows54.head
  · exact Odd54HeadRows.extract start top few aLower sorted mass Odd54Rows55.head
  · exact Odd54HeadRows.extract start top few aLower sorted mass Odd54Rows56.head
  exact Odd54HeadRows.extract start top few aLower sorted mass Odd54Rows57.head

theorem late_covers {m s t a b : Nat} (lo : 54≤m) (hi : m≤57)
    (later : 4*m+8≤s) (top : s≤8*m+1) (few : t<30)
    (aLower : Odd54LateRows.orderFloor m s≤a) (bLower : Odd54LateRows.orderFloor m s≤b)
    (mass : a+b=s+t) :
    Odd54Ramp.ceiling m a+Odd54Ramp.ceiling m b≤
      Odd54Ramp.ceiling m s+max (Odd54LateRows.credit m t a) (Odd54LateRows.credit m t b) := by
  have cases : m=54 ∨ m=55 ∨ m=56 ∨ m=57 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact Odd54LateRows.covers (by decide) (by decide) Odd54Rows54.credits Odd54Rows54.tail later top few aLower bLower mass
  · exact Odd54LateRows.covers (by decide) (by decide) Odd54Rows55.credits Odd54Rows55.tail later top few aLower bLower mass
  · exact Odd54LateRows.covers (by decide) (by decide) Odd54Rows56.credits Odd54Rows56.tail later top few aLower bLower mass
  exact Odd54LateRows.covers (by decide) (by decide) Odd54Rows57.credits Odd54Rows57.tail later top few aLower bLower mass

end Erdos556External.Odd54Numbers
