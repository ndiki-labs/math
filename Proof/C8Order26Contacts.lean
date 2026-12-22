module
public meta import Lean.PrivateName
import all C8OrderTwentyFive

/-! Christian Hissibini, private. Three more rim orders have explicit bounds
on contacts from an exterior vertex. -/
namespace Erdos556External.C8Order26Contacts
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

macro "order26ContactsFact%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8AnchorContacts h.getId))

macro "order26RimFact%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8LongestAttachments h.getId))

private def possible (m k : Nat) : Bool :=
  (order26ContactsFact% Erdos556External.C8AnchorContacts.possible) m k

private theorem at23 : possible 23 10=false := by decide +kernel
private theorem at24 : possible 24 11=false := by decide +kernel
private theorem at25 : possible 25 11=false := by decide +kernel

def outlet (m : Nat) := if m=23 then 9 else if m=24 ∨ m=25 then 10 else C8Order25Contacts.outlet m

theorem bound {n m : Nat} (G : Graph n) (f : Fin m → Fin n) (lo : 12≤m)
    (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast (m+1)) (avoid : ¬ContainsExact G 8)
    {x : Fin n} (away : ∀ i,x≠f i) : G.neighbourCountOn f x≤outlet m := by
  classical
  have feasible (k : Nat) (paid : k≤G.neighbourCountOn f x) : possible m k=true := by
    let present (i : Fin m) := decide (G.Adj x (f i))
    rw [Graph.neighbourCountOn_eq_countP] at paid
    apply (order26RimFact% Erdos556External.C8LongestAttachments.possible_of_count)
      (order26ContactsFact% Erdos556External.C8AnchorContacts.compatible)
      present m (List.finRange m) k (by simp) (List.nodup_finRange _) paid
    intro i _ j _ _ paidI paidJ
    have a : G.Adj x (f i) := of_decide_eq_true paidI
    have b : G.Adj x (f j) := of_decide_eq_true paidJ
    change (!(decide (cycleStep i 1=j ∨ cycleStep j 1=i ∨ cycleStep i 6=j ∨ cycleStep j 6=i)))=true
    simp only [Bool.not_eq_true',decide_eq_false_iff_not]
    intro conflict
    rcases conflict with near|near|far|far
    · exact (order26RimFact% Erdos556External.C8LongestAttachments.noConsecutive)
        G f (by omega) once rim longest away i a (near.symm ▸ b)
    · exact (order26RimFact% Erdos556External.C8LongestAttachments.noConsecutive)
        G f (by omega) once rim longest away j b (near.symm ▸ a)
    · exact (order26RimFact% Erdos556External.C8LongestAttachments.noSix)
        G f (by omega) once rim avoid away i a (far.symm ▸ b)
    exact (order26RimFact% Erdos556External.C8LongestAttachments.noSix)
      G f (by omega) once rim avoid away j b (far.symm ▸ a)
  by_cases atTwentyThree : m=23
  · subst m
    by_contra failed
    change ¬G.neighbourCountOn f x≤9 at failed
    have yes := feasible 10 (by omega)
    rw [at23] at yes
    contradiction
  by_cases special : m=24 ∨ m=25
  · rw [outlet,if_neg atTwentyThree,if_pos special]
    by_contra failed
    have yes := feasible 11 (by omega)
    rcases special with rfl|rfl
    · rw [at24] at yes
      contradiction
    rw [at25] at yes
    contradiction
  simpa [outlet,atTwentyThree,special] using C8Order25Contacts.bound G f lo once rim longest avoid away

#print axioms bound
end Erdos556External.C8Order26Contacts
