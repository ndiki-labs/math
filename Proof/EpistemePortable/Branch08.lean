module
public import EpistemePortable.Statement
import all TeamC62
import all TeamC60
import all TeamC64
import all TeamC66
import all TeamC68
import all TeamC70
import all TeamC72
import all TeamC5
import all Erdos556External.EvenPaidRange82
import all Master74Range
import all Erdos556External.Even116Ramsey
import all Erdos556External.C6Canonical

namespace EpistemePortable.Branch08
open Erdos556
set_option autoImplicit false

public theorem case188 : ∀ n : Nat, 232≤n → n%2=0 → EpistemePortable.RamseyProperty n (4*n-3) := Erdos556External.Even116Ramsey.from232
#print axioms case188

public theorem case191 : ∀ n : Nat, 82≤n → n≤92 → n%2=0 → EpistemePortable.RamseyProperty n (4*n-3) := Erdos556External.EvenPaidRange82.ramsey_extension
#print axioms case191

public theorem case197 : ∀ n : Nat, 74≤n → n≤80 → n%2=0 → EpistemePortable.RamseyProperty n (4*n-3) := Erdos556External.Master74Range.ramsey_extension
#print axioms case197

public theorem case201 : EpistemePortable.RamseyProperty 6 21 := Erdos556External.C6Canonical.ramsey
#print axioms case201

public theorem case204 : EpistemePortable.RamseyProperty 72 285 := Erdos556External.TeamC72.ramsey
#print axioms case204

public theorem case207 : EpistemePortable.RamseyProperty 70 277 := Erdos556External.TeamC70.ramsey
#print axioms case207

public theorem case210 : EpistemePortable.RamseyProperty 68 269 := Erdos556External.TeamC68.ramsey
#print axioms case210

public theorem case213 : EpistemePortable.RamseyProperty 66 261 := Erdos556External.TeamC66.ramsey
#print axioms case213

public theorem case216 : EpistemePortable.RamseyProperty 64 253 := Erdos556External.TeamC64.ramsey
#print axioms case216

public theorem case219 : EpistemePortable.RamseyProperty 62 245 := Erdos556External.TeamC62.ramsey
#print axioms case219

public theorem case222 : EpistemePortable.RamseyProperty 60 237 := Erdos556External.TeamC60.ramsey
#print axioms case222

public theorem case323 : EpistemePortable.RamseyProperty 5 17 := Erdos556External.TeamC5.ramsey
#print axioms case323

end EpistemePortable.Branch08
