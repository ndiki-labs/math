module
import all C7OuterBudget
namespace Erdos556External.C7OuterNumeric
open C7OuterBudget C7OuterLedger
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 31000
def need (l r : Nat) : Nat := if l≤8 ∨ r≤10 then 1 else 2
def score (l r p q : Nat) : Nat :=
  let k := 25-(p+q)
  p*q+price k+k+(r-q)*loss p q+(l-p)*loss q p
theorem sparse : ∀ l : Fin 10,7≤l.val→∀ r : Fin 13,l.val≤r.val→18≤l.val+r.val→
    ∀ p : Fin 10,5≤p.val→p.val≤l.val→∀ q : Fin 13,5≤q.val→q.val+2≤r.val→12≤p.val+q.val→
    score l.val r.val p.val q.val<need l.val r.val*q.val+100 := by decide +kernel
#print axioms sparse
end Erdos556External.C7OuterNumeric
