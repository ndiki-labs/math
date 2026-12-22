module
import all TeamC68CutCheck

/-! Christian Hissibini, private candidate. The minimal induced graph
uses only these hereditary bounds. The schedule may vary with order. -/
namespace Erdos556External.TeamC68Profile

open Even47Numerics
open EvenPaidNumerics (paidCut degreeFloor)
set_option autoImplicit false

structure Profile (k : Nat) where
  cap : Nat → Nat
  degree : Nat → Nat
  links : Nat → Nat
  small : ∀ s, s≤base k → s≠134 → smallCap k s≤cap s
  step : ∀ s, base k<s → s≤order k → s≠135 → cap (s-1)+(degree s-1)≤cap s
  triangle : ∀ s, base k<s → s≤order k → s≠135 → triangleCap k s≤cap s
  linksBound : ∀ s, base k<s → s≤order k → s≠135 → links s≤26
  cut : ∀ s t a b, base k<s → s≤order k → s≠135 → t<links s → a+b=s+t →
    degree s+1≤a → degree s+1≤b → TeamC68CutCheck.Paid cap s (degree s) t a b
  terminal : 3*cap (order k)<pairs (order k)

  exceptional134 : cap 134=4455
  exceptional135 : cap 135=4490

end Erdos556External.TeamC68Profile
