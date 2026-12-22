module
import all C13PentagonMotifWindows

/-! Christian Hissibini, private. Joint bound from the three individual
and three paired attachment charges. -/
namespace Erdos556External.C13Order49ThreePentagonBudget
open C13PentagonMotifWindows (credit)
set_option autoImplicit false

def paired (m q one cut other : Nat) : Nat :=
  min (2*one) (min other (if cut=0 then 4*m else 4*m-credit 1 q))

def attachmentCeiling (m q one u v w : Nat) (pairBound : Nat → Nat) : Nat :=
  let x := paired m q one u (pairBound u)
  let y := paired m q one v (pairBound v)
  let z := paired m q one w (pairBound w)
  min (3*one) (min ((x+y+z)/2) (min x (min y z)+one))

end Erdos556External.C13Order49ThreePentagonBudget
