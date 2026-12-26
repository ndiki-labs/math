module
public import EpistemePortable.Statement
import all Erdos556External.MasterKnownCases

namespace EpistemePortable.BranchKnown
open Erdos556
set_option autoImplicit false

public theorem tail : ∀ n : Nat, 582 ≤ n → EpistemePortable.RamseyProperty n (4*n-3) := fun n h => Erdos556External.MasterKnownCases.ramsey_known (Or.inr (Or.inr (Or.inr h)))
#print axioms tail

public theorem four : ∀ n : Nat, n = 4 → EpistemePortable.RamseyProperty n (4*n-3) := fun n h => Erdos556External.MasterKnownCases.ramsey_known (Or.inl h)
#print axioms four

public theorem nine : ∀ n : Nat, n = 9 → EpistemePortable.RamseyProperty n (4*n-3) := fun n h => Erdos556External.MasterKnownCases.ramsey_known (Or.inr (Or.inl h))
#print axioms nine

public theorem eleven : ∀ n : Nat, n = 11 → EpistemePortable.RamseyProperty n (4*n-3) := fun n h => Erdos556External.MasterKnownCases.ramsey_known (Or.inr (Or.inr (Or.inl h)))
#print axioms eleven

end EpistemePortable.BranchKnown
