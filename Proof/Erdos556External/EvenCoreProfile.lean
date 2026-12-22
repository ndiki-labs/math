module
import all Erdos556External.EvenPaidNumerics

/-! Christian Hissibini, private candidate. The minimal induced graph
uses only these hereditary bounds. The schedule may vary with order. -/
namespace Erdos556External.EvenCoreProfile

open Even47Numerics
open EvenPaidNumerics (paidCut degreeFloor)
set_option autoImplicit false

structure Profile (k : Nat) where
  cap : Nat → Nat
  degree : Nat → Nat
  links : Nat → Nat
  small : ∀ s, s≤base k → smallCap k s≤cap s
  step : ∀ s, base k<s → s≤order k → cap (s-1)+(degree s-1)≤cap s
  triangle : ∀ s, base k<s → s≤order k → triangleCap k s≤cap s
  linksBound : ∀ s, base k<s → s≤order k → links s≤26
  cut : ∀ s t a b, base k<s → s≤order k → t<links s → a+b=s+t →
    degree s+1≤a → degree s+1≤b → paidCut cap t a b≤cap s
  terminal : 3*cap (order k)<pairs (order k)

def Profile.of_paid {k : Nat} (P : EvenPaidNumerics.Profile k) : Profile k :=
  { cap := P.cap
    degree := degreeFloor
    links := fun _ => 26
    small := P.small
    step := P.step
    triangle := P.triangle
    linksBound := fun _ _ _ => Nat.le_refl _
    cut := by
      intro s t a b lower upper few split left right
      have bound : quarterCeil s+6≤degreeFloor s := Nat.le_max_left _ _
      exact P.cut s t a b lower upper (by omega) split (by omega) (by omega)
    terminal := P.terminal }

#print axioms Profile.of_paid

end Erdos556External.EvenCoreProfile
