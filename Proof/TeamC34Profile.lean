module
import all TeamC34CutCheck

/-! Christian Hissibini, private candidate. The minimal induced graph
uses only these hereditary bounds. The schedule may vary with order. -/
namespace Erdos556External.TeamC34Profile

open Even47Numerics
open EvenPaidNumerics (paidCut degreeFloor)
set_option autoImplicit false

structure Profile (k : Nat) where
  cap : Nat → Nat
  degree : Nat → Nat
  links : Nat → Nat
  small : ∀ s, s≤base k → s≠66 → smallCap k s≤cap s
  step : ∀ s, base k<s → s≤order k → s≠67 → cap (s-1)+(degree s-1)≤cap s
  triangle : ∀ s, base k<s → s≤order k → s≠67 → triangleCap k s≤cap s
  linksBound : ∀ s, base k<s → s≤order k → s≠67 → links s≤26
  cut : ∀ s t a b, base k<s → s≤order k → s≠67 → t<links s → a+b=s+t →
    degree s+1≤a → degree s+1≤b → TeamC34CutCheck.Paid cap s (degree s) t a b
  terminal : 3*cap (order k)<pairs (order k)

  exceptional66 : cap 66=1072
  exceptional67 : cap 67=1090

end Erdos556External.TeamC34Profile
