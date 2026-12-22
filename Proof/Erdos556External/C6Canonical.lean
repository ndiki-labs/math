module
import all Erdos556External.C6StructuralRamsey
import all Erdos556.RamseyBridge

namespace Erdos556External.C6Canonical
set_option autoImplicit false

theorem ramsey : Erdos556.RamseyProperty 6 21 :=
  C6StructuralRamsey.ramseyProperty

theorem annexA : Erdos556.AnnexA 6 21 :=
  (Erdos556.annexA_iff_ramseyProperty (by decide)).2 ramsey

theorem least_order : ∃ r : Nat,Erdos556.IsCycleRamseyNumber 6 r ∧ r≤21 :=
  Erdos556.leastCycleRamseyOrder ramsey

#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.C6Canonical
