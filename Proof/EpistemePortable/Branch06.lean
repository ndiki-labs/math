module
public import EpistemePortable.Statement
import all Odd95107Unified
import all TeamC40
import all TeamC26
import all TeamOdd81To83
import all Odd8587Unified
import all TeamC38
import all Odd8993Unified
import all TeamC42
import all TeamC20
import all TeamC28
import all TeamOdd109To115
import all TeamC117
import all TeamC119
import all TeamC16
import all TeamC44
import all TeamC34
import all OddRange129

namespace EpistemePortable.Branch06
open Erdos556
set_option autoImplicit false

public theorem case166 : EpistemePortable.RamseyProperty 16 61 := Erdos556External.TeamC16.ramsey
#print axioms case166

public theorem case172 : EpistemePortable.RamseyProperty 20 77 := Erdos556External.TeamC20.ramsey
#print axioms case172

public theorem case181 : EpistemePortable.RamseyProperty 26 101 := Erdos556External.TeamC26.ramsey
#print axioms case181

public theorem case184 : EpistemePortable.RamseyProperty 28 109 := Erdos556External.TeamC28.ramsey
#print axioms case184

public theorem case246 : EpistemePortable.RamseyProperty 44 173 := Erdos556External.TeamC44.ramsey
#print axioms case246

public theorem case249 : EpistemePortable.RamseyProperty 42 165 := Erdos556External.TeamC42.ramsey
#print axioms case249

public theorem case252 : EpistemePortable.RamseyProperty 40 157 := Erdos556External.TeamC40.ramsey
#print axioms case252

public theorem case255 : EpistemePortable.RamseyProperty 38 149 := Erdos556External.TeamC38.ramsey
#print axioms case255

public theorem case261 : EpistemePortable.RamseyProperty 34 133 := Erdos556External.TeamC34.ramsey
#print axioms case261

public theorem case319 : ∀ n : Nat, 129≤n → n≤129 → n%2=1 → EpistemePortable.RamseyProperty n (4*n-3) := Erdos556External.OddRange129.ramsey_extension
#print axioms case319

public theorem case338 : EpistemePortable.RamseyProperty 119 473 := Erdos556External.TeamC119.ramsey
#print axioms case338

public theorem case341 : EpistemePortable.RamseyProperty 117 465 := Erdos556External.TeamC117.ramsey
#print axioms case341

public theorem case344 : EpistemePortable.RamseyProperty 109 433 := Erdos556External.TeamOdd109To115.ramsey109
#print axioms case344

public theorem case347 : EpistemePortable.RamseyProperty 111 441 := Erdos556External.TeamOdd109To115.ramsey111
#print axioms case347

public theorem case350 : EpistemePortable.RamseyProperty 113 449 := Erdos556External.TeamOdd109To115.ramsey113
#print axioms case350

public theorem case353 : EpistemePortable.RamseyProperty 115 457 := Erdos556External.TeamOdd109To115.ramsey115
#print axioms case353

public theorem case355 : ∀ n : Nat, 95 ≤ n → n ≤ 107 → n % 2 = 1 → EpistemePortable.RamseyProperty n (4*n-3) := Erdos556External.Odd95107Unified.ramsey
#print axioms case355

public theorem case358 : ∀ n : Nat, 89 ≤ n → n ≤ 93 → n % 2 = 1 → EpistemePortable.RamseyProperty n (4*n-3) := Erdos556External.Odd8993Unified.ramsey
#print axioms case358

public theorem case361 : ∀ n : Nat, 85 ≤ n → n ≤ 87 → n % 2 = 1 → EpistemePortable.RamseyProperty n (4*n-3) := Erdos556External.Odd8587Unified.ramsey
#print axioms case361

public theorem case364 : ∀ n : Nat, 81 ≤ n → n ≤ 83 → n % 2 = 1 → EpistemePortable.RamseyProperty n (4*n-3) := Erdos556External.TeamOdd81To83.ramsey
#print axioms case364

end EpistemePortable.Branch06
