module
import all TeamC58CutCheck

/-! Christian Hissibini, private candidate. The minimal induced graph
uses only these hereditary bounds. The schedule may vary with order. -/
namespace Erdos556External.TeamC58Profile

open Even47Numerics
open EvenPaidNumerics (paidCut degreeFloor)
set_option autoImplicit false

structure Profile (k : Nat) where
  cap : Nat → Nat
  degree : Nat → Nat
  links : Nat → Nat
  small : ∀ s, s≤base k → s≠114 → smallCap k s≤cap s
  step : ∀ s, base k<s → s≤order k → s≠115 → cap (s-1)+(degree s-1)≤cap s
  triangle : ∀ s, base k<s → s≤order k → s≠115 → triangleCap k s≤cap s
  linksBound : ∀ s, base k<s → s≤order k → s≠115 → links s≤26
  cut : ∀ s t a b, base k<s → s≤order k → s≠115 → t<links s → a+b=s+t →
    degree s+1≤a → degree s+1≤b → TeamC58CutCheck.Paid cap s (degree s) t a b
  terminal : 3*cap (order k)<pairs (order k)

  exceptional114 : cap 114=3220
  exceptional115 : cap 115=3250

end Erdos556External.TeamC58Profile
