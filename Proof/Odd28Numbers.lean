module
import all Odd28HeadCheck
import all Odd28CreditAll
import all Odd28TailCheck
namespace Erdos556External.Odd28Numbers
open FiniteBooleanRows
set_option maxRecDepth 32768
set_option maxHeartbeats 7000000

export Odd28HeadRows (Paid Fits credit missingCap degreeAfter)

theorem covers {m s t a z : Nat} (lo : 28≤m) (hi : m≤28) (start : 4*m+1≤s)
    (top : s≤4*m+3) (few : t<28) (aLower : degreeAfter m s t+1≤a) (sorted : a≤z)
    (mass : a+z+t=s) : Paid m s t a z ∨ (2*m+1≤a+t ∧ 2*m+1≤z+t ∧ (t<26 → Fits m s t a z)) := by
  have eq : m=28 := by omega
  subst m
  exact Odd28HeadRows.extract start top few aLower sorted mass head

theorem late_covers {m s t a b : Nat} (lo : 28≤m) (hi : m≤28)
    (later : 4*m+4≤s) (top : s≤8*m+1) (few : t<Odd28LateRows.links s)
    (aLower : Odd28LateRows.orderFloor m s≤a) (bLower : Odd28LateRows.orderFloor m s≤b)
    (mass : a+b=s+t) :
    Odd28LateRows.Paid m s (Odd28Ramp.minimumDegree m s) t a b := by
  have eq : m=28 := by omega
  subst m
  exact Odd28LateRows.covers (by decide) (by decide) credits tail later top few aLower bLower mass

theorem stock (s : Fin 226) (later : 113≤s.val) :
    36≤Odd28Ramp.minimumDegree 28 s.val ∧ s.val+10≤4*Odd28Ramp.minimumDegree 28 s.val := by
  have checked : ∀ j : Fin 226,113≤j.val →
      36≤Odd28Ramp.minimumDegree 28 j.val ∧ j.val+10≤4*Odd28Ramp.minimumDegree 28 j.val := by
    decide +kernel
  exact checked s later

#print axioms stock
#print axioms covers
#print axioms late_covers
end Erdos556External.Odd28Numbers
