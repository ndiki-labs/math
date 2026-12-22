module
import all C46ClosureNumbers

namespace Erdos556External.C44ClosureNumbers

set_option autoImplicit false

def Crossing (q r t d budget : Nat) : Prop :=
  q+r=43 ∧ C46ClosureNumbers.Ranked 44 q r t d budget

instance (q r t d budget : Nat) : Decidable (Crossing q r t d budget) := by
  unfold Crossing
  infer_instance

end Erdos556External.C44ClosureNumbers
