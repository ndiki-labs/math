module
import all Erdos556External.CoupledAdaptiveFrame291
import all Erdos556External.PeelingBudgetIdentity

/-! Private R68 candidate, Christian Hissibini. All admissible m,p
are covered, not just the successful rows printed by a script. The same
g is used for all diagonal side profiles, before the cleaning is known.
Small exact Nat guards are checked by decide, no native_decide. The
accepted recursive deletion budget is identified by budget_formula.
These numerical supports alone prove neither a graph nor Ramsey583.
-/
namespace Erdos556External.CoupledJProfiles291ShardBase
open CoupledAdaptiveFrame291
set_option autoImplicit false
set_option maxRecDepth 65536

def Admissible (m p : Nat) : Prop :=
  2*m≤p ∧ p≤2*m+84 ∧ 32*m*m<9*((4*m+1-p)*(4*m+1-p))
instance (m p : Nat) : Decidable (Admissible m p) := inferInstanceAs (Decidable (_ ∧ _))

def Valid (m p g : Nat) : Prop :=
  2*g-3≤p-1 ∧ 2*g-3+2≤p+(3*m+1) ∧ p+2<2*((2*g-3)+1) ∧
  (8*m+1-p)^2/4+2*p+(3*m+1)-2+
    ((2*g-3)*(p-1)-((2*g-3)*((2*g-3)+1))/2)<CoreBudgetTail.dominantFloor m
instance (m p g : Nat) : Decidable (Valid m p g) := inferInstanceAs (Decidable (_ ∧ _))

end Erdos556External.CoupledJProfiles291ShardBase
