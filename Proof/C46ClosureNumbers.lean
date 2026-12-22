module
import all Erdos556External.FiniteBooleanRows

namespace Erdos556External.C46ClosureNumbers
set_option autoImplicit false

def Ranked (target q r t d budget : Nat) : Prop :=
  r≤t ∧ target≤2*(d-(t-r)) ∧ target≤2*q ∧
    ∀ i : Fin r,target≤max (d-(t-r)) (q-1+i.val)+(q-budget/(t-i.val))

instance (target q r t d budget : Nat) : Decidable (Ranked target q r t d budget) := by unfold Ranked; infer_instance

def Numeric (target q r t d budget : Nat) : Prop := q+r=target ∧ Ranked target q r t d budget

instance (target q r t d budget : Nat) : Decidable (Numeric target q r t d budget) := by unfold Numeric; infer_instance

def Crossing (q r t d budget : Nat) : Prop := q+r=45 ∧ Ranked 46 q r t d budget

instance (q r t d budget : Nat) : Decidable (Crossing q r t d budget) := by unfold Crossing; infer_instance

end Erdos556External.C46ClosureNumbers
