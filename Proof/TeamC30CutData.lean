module
import all TeamC30CutJoin
import all TeamC30CutTerminal

namespace Erdos556External.TeamC30CutData
open TeamC30CutRows TeamC30CutTables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxHeartbeats 900000

def profile : TeamC30Profile.Profile 15 TeamC30CutCheck.Paid :=
  from_rows rows_pass TeamC30CutTerminal.strict

end Erdos556External.TeamC30CutData
