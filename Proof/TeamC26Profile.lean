module
import all Erdos556External.Even47GraphCaps
import all Erdos556External.EvenPaidSeparator

/-! Christian Hissibini, private candidate. The minimal induced graph
uses only these hereditary bounds. The schedule may vary with order. -/
namespace Erdos556External.TeamC26Profile

open Even47Numerics
open EvenPaidNumerics (paidCut degreeFloor)
set_option autoImplicit false

abbrev Payment := (Nat → Nat) → Nat → Nat → Nat → Nat → Nat → Prop

structure Profile (k : Nat) (paid : Payment) where
  cap : Nat → Nat
  degree : Nat → Nat
  links : Nat → Nat
  small : ∀ s, s≤base k → s≠50 → smallCap k s≤cap s
  step : ∀ s, base k<s → s≤order k → s≠51 → cap (s-1)+(degree s-1)≤cap s
  triangle : ∀ s, base k<s → s≤order k → s≠51 → triangleCap k s≤cap s
  linksBound : ∀ s, base k<s → s≤order k → s≠51 → links s≤26
  cut : ∀ s t a b, base k<s → s≤order k → s≠51 → t<links s → a+b=s+t →
    degree s+1≤a → degree s+1≤b → paid cap s (degree s) t a b
  terminal : 3*cap (order k)<pairs (order k)

  exceptional50 : cap 50=612
  exceptional51 : cap 51=626

end Erdos556External.TeamC26Profile
