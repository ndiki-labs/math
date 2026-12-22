module
import all TeamC10Shorten
namespace Erdos556External.TeamC10CloseDetour
set_option autoImplicit false

theorem shortDetours : TeamC10CloseKernel.ShortDetours := by
  intro V _ p r G order lower minimum size network pLong roof rLong rSmall
  omega

theorem close : TeamC10Bicycle.Closer :=
  TeamC10CloseKernel.close shorten shortDetours

#print axioms close
end Erdos556External.TeamC10CloseDetour
