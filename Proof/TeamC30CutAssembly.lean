module
import all TeamC30Core
import all TeamC30LocalPaid
import all TeamC30SplitPaid

namespace Erdos556External.TeamC30CutAssembly
set_option autoImplicit false

theorem engine : TeamC30Core.CutEngine TeamC30CutCheck.Paid :=
  TeamC30CutCheck.actual TeamC30CutCheck.anchorEngine TeamC30SplitPaid.engine TeamC30LocalPaid.engine

#check engine
#print axioms engine
end Erdos556External.TeamC30CutAssembly
