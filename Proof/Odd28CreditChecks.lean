module
import all Odd28LateRows

namespace Erdos556External.Odd28CreditChecks
open FiniteBooleanRows
set_option autoImplicit false
def creditCell (i : Nat) : Bool :=
  let s := Odd28LateRows.creditOrder 28 (i/11)
  let cut := i%11
  if 15+cut<Odd28LateRows.links s
  then Odd28LateRows.row 28 s (15+cut) (decide (cut≠0)) else true
end Erdos556External.Odd28CreditChecks
