module
import all Odd26LateRows
namespace Erdos556External.Odd26CreditChecks
open FiniteBooleanRows
set_option autoImplicit false

def cell (i : Nat) : Bool :=
  let s := Odd26LateRows.creditOrder 26 (i/12)
  let cut := i%12
  if 14+cut<Odd26LateRows.links s then Odd26LateRows.row 26 s (14+cut) (decide (cut≠0)) else true

end Erdos556External.Odd26CreditChecks
