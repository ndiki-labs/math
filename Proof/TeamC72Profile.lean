module
import all Erdos556External.EvenPaidNumerics

/-! Christian Hissibini, private candidate. The minimal induced graph
uses only these hereditary bounds. The schedule may vary with order. -/
namespace Erdos556External.TeamC72Profile

open Even47Numerics
open EvenPaidNumerics (paidCut degreeFloor)
set_option autoImplicit false

structure Profile (k : Nat) where
  cap : Nat → Nat
  degree : Nat → Nat
  links : Nat → Nat
  small : ∀ s, s≤base k → smallCap k s≤cap s
  step : ∀ s, base k<s → s≤order k → s≠144 → cap (s-1)+(degree s-1)≤cap s
  triangle : ∀ s, base k<s → s≤order k → s≠144 → triangleCap k s≤cap s
  linksBound : ∀ s, base k<s → s≤order k → s≠144 → links s≤26
  cut : ∀ s t a b, base k<s → s≤order k → s≠144 → t<links s → a+b=s+t →
    degree s+1≤a → degree s+1≤b → paidCut cap t a b≤cap s
  terminal : 3*cap (order k)<pairs (order k)

  exceptional : cap 144=5120

end Erdos556External.TeamC72Profile
