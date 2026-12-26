module
public import EpistemePortable.Statement
import all TeamC33
import all TeamC21
import all TeamC15

namespace EpistemePortable.Branch01
open Erdos556
set_option autoImplicit false

public theorem case130 : EpistemePortable.RamseyProperty 21 81 := Erdos556External.TeamC21.ramsey
#print axioms case130

public theorem case145 : EpistemePortable.RamseyProperty 15 57 := Erdos556External.TeamC15.ramsey
#print axioms case145

public theorem case422 : EpistemePortable.RamseyProperty 33 129 := Erdos556External.TeamC33.ramsey
#print axioms case422

end EpistemePortable.Branch01
