module
import all Odd27LateRows
namespace Erdos556External.Odd27CreditChecks
open FiniteBooleanRows
set_option autoImplicit false

def cell (i : Nat) : Bool :=
  let s := Odd27LateRows.creditOrder 27 (i/12)
  let cut := i%12
  if 14+cut<Odd27LateRows.links s then Odd27LateRows.row 27 s (14+cut) (decide (cut≠0)) else true

end Erdos556External.Odd27CreditChecks
