module
public meta import Lean.PrivateName
import all C8OrderTwentyFour

/-! Christian Hissibini, private. The rims of orders 21 and 22 admit
at most nine contacts from a single exterior vertex. -/
namespace Erdos556External.C8Order25Contacts
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

macro "order25ContactsFact%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8AnchorContacts h.getId))

macro "order25RimFact%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8LongestAttachments h.getId))

private def possible (m k : Nat) : Bool :=
  (order25ContactsFact% Erdos556External.C8AnchorContacts.possible) m k

private theorem at21 : possible 21 10=false := by decide +kernel
private theorem at22 : possible 22 10=false := by decide +kernel

def outlet (m : Nat) := if m=21 ∨ m=22 then 9 else C8AnchorContacts.outlet m

theorem bound {n m : Nat} (G : Graph n) (f : Fin m → Fin n) (lo : 12≤m)
    (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast (m+1)) (avoid : ¬ContainsExact G 8)
    {x : Fin n} (away : ∀ i,x≠f i) : G.neighbourCountOn f x≤outlet m := by
  classical
  by_cases special : m=21 ∨ m=22
  · rw [outlet,if_pos special]
    by_contra failed
    let present (i : Fin m) := decide (G.Adj x (f i))
    have many : 10≤(List.finRange m).countP present := by
      rw [Graph.neighbourCountOn_eq_countP] at failed
      exact Nat.succ_le_of_lt (Nat.lt_of_not_ge failed)
    have yes : possible m 10=true := by
      apply (order25RimFact% Erdos556External.C8LongestAttachments.possible_of_count)
        (order25ContactsFact% Erdos556External.C8AnchorContacts.compatible)
        present m (List.finRange m) 10 (by simp) (List.nodup_finRange _) many
      intro i _ j _ _ paidI paidJ
      have a : G.Adj x (f i) := of_decide_eq_true paidI
      have b : G.Adj x (f j) := of_decide_eq_true paidJ
      change (!(decide (cycleStep i 1=j ∨ cycleStep j 1=i ∨ cycleStep i 6=j ∨ cycleStep j 6=i)))=true
      simp only [Bool.not_eq_true',decide_eq_false_iff_not]
      intro conflict
      rcases conflict with near|near|far|far
      · exact (order25RimFact% Erdos556External.C8LongestAttachments.noConsecutive)
          G f (by omega) once rim longest away i a (near.symm ▸ b)
      · exact (order25RimFact% Erdos556External.C8LongestAttachments.noConsecutive)
          G f (by omega) once rim longest away j b (near.symm ▸ a)
      · exact (order25RimFact% Erdos556External.C8LongestAttachments.noSix)
          G f (by omega) once rim avoid away i a (far.symm ▸ b)
      exact (order25RimFact% Erdos556External.C8LongestAttachments.noSix)
        G f (by omega) once rim avoid away j b (far.symm ▸ a)
    rcases special with rfl|rfl
    · rw [at21] at yes
      contradiction
    rw [at22] at yes
    contradiction
  simpa [outlet,special] using C8AnchorContacts.bound G f lo once rim longest avoid away

#print axioms bound
end Erdos556External.C8Order25Contacts
