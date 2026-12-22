module
import Lean.Elab.Tactic.Omega

/-! Christian Hissibini, private. An edge budget for a separator shared
by two or three unions. The integer credit comes from counting actual
missing edges in a larger union than the cut itself. -/
namespace Erdos556External.SeparatorCreditArithmetic

set_option autoImplicit false

def credit (completeCut completeSide hereditary : Nat) : Nat :=
  completeCut-(completeSide-hereditary)

theorem lift_credit {e completeCut completeSide hereditary cut : Nat}
    (bounded : e≤hereditary) (missing : e+completeCut≤completeSide+cut) :
    e+credit completeCut completeSide hereditary≤hereditary+cut := by
  unfold credit
  omega

theorem two {total one two cut capOne capTwo creditOne : Nat}
    (glued : total+cut=one+two) (first : one+creditOne≤capOne+cut) (second : two≤capTwo) :
    total+creditOne≤capOne+capTwo := by
  omega

theorem three {total one two three cut capOne capTwo capThree creditOne creditTwo : Nat}
    (glued : total+2*cut=one+two+three)
    (first : one+creditOne≤capOne+cut) (second : two+creditTwo≤capTwo+cut) (third : three≤capThree) :
    total+creditOne+creditTwo≤capOne+capTwo+capThree := by
  omega

#print axioms lift_credit
#print axioms two
#print axioms three

end Erdos556External.SeparatorCreditArithmetic
