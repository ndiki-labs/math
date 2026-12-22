module
import all RamseyC9
import all RamseyC11
import all Erdos556.RamseyBridge
import all Erdos556External.MasterTail582
import all Erdos556External.SmallC4Thirteen

/-! Private necessary canonical composition, Christian Hissibini.
Selected before source in CANONICAL-BASE-CASES-COMPOSITION-r1.md.
No original is changed; accepted roots are consumed in the master context.
The remaining proposition below is an OPEN obligation, never an axiom.
This file does not assert the full MasterStatement. -/
namespace Erdos556External.MasterKnownCases
set_option autoImplicit false

def Known (n : Nat) : Prop := n=4 ∨ n=9 ∨ n=11 ∨ 582≤n

/-- Actual colouring property, with no accepted theorem passed as a premise. -/
theorem ramsey_known {n : Nat} (known : Known n) :
    Erdos556.RamseyProperty n (4*n-3) := by
  rcases known with four | nine | eleven | tail
  · subst n
    exact SmallC4Thirteen.ramseyProperty_four
  · subst n
    exact RamseyC9.ramseyNumber33.1
  · subst n
    exact RamseyC11.ramseyNumber41.1
  · exact MasterTail582.ramseyProperty_all_from582 n tail

theorem annexA_known {n : Nat} (known : Known n) :
    Erdos556.AnnexA n (4*n-3) := by
  have positive : 2≤n := by rcases known with h|h|h|h <;> omega
  exact (Erdos556.annexA_iff_ramseyProperty positive).2 (ramsey_known known)

/-- Ramsey comparison uses a genuine least colouring order. -/
theorem least_order_known {n : Nat} (known : Known n) :
    ∃ r : Nat,Erdos556.IsCycleRamseyNumber n r ∧ r≤4*n-3 :=
  Erdos556.leastCycleRamseyOrder (ramsey_known known)

/-- Still OPEN: a definition of the required lower-domain proposition only. -/
def RemainingLower : Prop :=
  ∀ n : Nat,5≤n → n<582 → n≠9 → n≠11 →
    Erdos556.RamseyProperty n (4*n-3)

/-- This equivalence does not prove either side unconditionally. -/
theorem master_iff_remaining : Erdos556.MasterStatement ↔ RemainingLower := by
  constructor
  · intro master n lower _ _ _
    exact master n (by omega)
  · intro remaining n lower
    by_cases known : Known n
    · exact ramsey_known known
    · have notKnown : ¬(n=4 ∨ n=9 ∨ n=11 ∨ 582≤n) := known
      exact remaining n (by omega) (by omega) (by omega) (by omega)

/-- One composite review target. The open obligation is stated, not supplied. -/
theorem checked_cases_and_remaining :
    (∀ n : Nat,Known n → Erdos556.RamseyProperty n (4*n-3)) ∧
    (∀ n : Nat,Known n → Erdos556.AnnexA n (4*n-3)) ∧
    (∀ n : Nat,Known n → ∃ r : Nat,Erdos556.IsCycleRamseyNumber n r ∧ r≤4*n-3) ∧
    (Erdos556.MasterStatement ↔ RemainingLower) :=
  ⟨fun _ h => ramsey_known h,fun _ h => annexA_known h,
    fun _ h => least_order_known h,master_iff_remaining⟩

#print axioms ramsey_known
#print axioms annexA_known
#print axioms least_order_known
#print axioms master_iff_remaining
#print axioms checked_cases_and_remaining
end Erdos556External.MasterKnownCases
