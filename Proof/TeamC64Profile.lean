module
import all TeamC64CutCheck

/-! Christian Hissibini, private candidate. The minimal induced graph
uses only these hereditary bounds. The schedule may vary with order. -/
namespace Erdos556External.TeamC64Profile

open Even47Numerics
open EvenPaidNumerics (paidCut degreeFloor)
set_option autoImplicit false

structure Profile (k : Nat) where
  cap : Nat → Nat
  degree : Nat → Nat
  links : Nat → Nat
  small : ∀ s, s≤base k → s≠126 → smallCap k s≤cap s
  step : ∀ s, base k<s → s≤order k → s≠127 → cap (s-1)+(degree s-1)≤cap s
  triangle : ∀ s, base k<s → s≤order k → s≠127 → triangleCap k s≤cap s
  linksBound : ∀ s, base k<s → s≤order k → s≠127 → links s≤26
  cut : ∀ s t a b, base k<s → s≤order k → s≠127 → t<links s → a+b=s+t →
    degree s+1≤a → degree s+1≤b → TeamC64CutCheck.Paid cap s (degree s) t a b
  terminal : 3*cap (order k)<pairs (order k)

  exceptional126 : cap 126=3937
  exceptional127 : cap 127=3970

end Erdos556External.TeamC64Profile
