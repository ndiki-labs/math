module
import all Erdos556External.Even47GraphCaps
import all Erdos556External.EvenPaidSeparator

/-! Christian Hissibini, private candidate. The minimal induced graph
uses only these hereditary bounds. The schedule may vary with order. -/
namespace Erdos556External.TeamC24Profile

open Even47Numerics
open EvenPaidNumerics (paidCut degreeFloor)
set_option autoImplicit false

abbrev Payment := (Nat → Nat) → Nat → Nat → Nat → Nat → Nat → Prop

structure Profile (k : Nat) (paid : Payment) where
  cap : Nat → Nat
  degree : Nat → Nat
  links : Nat → Nat
  small : ∀ s, s≤base k → s≠46 → smallCap k s≤cap s
  step : ∀ s, base k<s → s≤order k → s≠47 → cap (s-1)+(degree s-1)≤cap s
  triangle : ∀ s, base k<s → s≤order k → s≠47 → triangleCap k s≤cap s
  linksBound : ∀ s, base k<s → s≤order k → s≠47 → links s≤24
  cut : ∀ s t a b, base k<s → s≤order k → s≠47 → t<links s → a+b=s+t →
    degree s+1≤a → degree s+1≤b → paid cap s (degree s) t a b
  terminal : 3*cap (order k)<pairs (order k)

  exceptional46 : cap 46=517
  exceptional47 : cap 47=530

end Erdos556External.TeamC24Profile
