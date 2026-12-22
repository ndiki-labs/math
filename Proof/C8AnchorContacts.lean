module
public meta import Lean.PrivateName
import all C8AnchorProfile

/-! Christian Hissibini, private. Sharpen three exterior attachment
counts using the excluded distances on a longest rim. -/
namespace Erdos556External.C8AnchorContacts
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

macro "anchorContactsBase%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8LongestAttachments h.getId))

private def compatible {m : Nat} (i j : Fin m) : Bool :=
  !(decide (cycleStep i 1=j ∨ cycleStep j 1=i ∨ cycleStep i 6=j ∨ cycleStep j 6=i))

private def possible (m k : Nat) : Bool :=
  (anchorContactsBase% Erdos556External.C8LongestAttachments.possible) compatible m (List.finRange m) k

private theorem at18 : possible 18 7=false := by decide +kernel
private theorem at19 : possible 19 9=false := by decide +kernel
private theorem at20 : possible 20 9=false := by decide +kernel

def outlet (m : Nat) : Nat :=
  if m=18 then 6 else if m=19 ∨ m=20 then 8 else C8Order23Geometry.contactCap m

theorem bound {n m : Nat} (G : Graph n) (f : Fin m → Fin n) (lo : 12≤m)
    (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast (m+1)) (avoid : ¬ContainsExact G 8)
    {x : Fin n} (away : ∀ i,x≠f i) : G.neighbourCountOn f x≤outlet m := by
  classical
  let present (i : Fin m) := decide (G.Adj x (f i))
  have feasible (k : Nat) (many : k≤G.neighbourCountOn f x) : possible m k=true := by
    rw [Graph.neighbourCountOn_eq_countP] at many
    apply (anchorContactsBase% Erdos556External.C8LongestAttachments.possible_of_count)
      compatible present m (List.finRange m) k (by simp) (List.nodup_finRange _) many
    intro i _ j _ _ paidI paidJ
    have a : G.Adj x (f i) := of_decide_eq_true paidI
    have b : G.Adj x (f j) := of_decide_eq_true paidJ
    simp only [compatible,Bool.not_eq_true',decide_eq_false_iff_not]
    intro conflict
    rcases conflict with near|near|far|far
    · exact (anchorContactsBase% Erdos556External.C8LongestAttachments.noConsecutive)
        G f (by omega) once rim longest away i a (near.symm ▸ b)
    · exact (anchorContactsBase% Erdos556External.C8LongestAttachments.noConsecutive)
        G f (by omega) once rim longest away j b (near.symm ▸ a)
    · exact (anchorContactsBase% Erdos556External.C8LongestAttachments.noSix)
        G f (by omega) once rim avoid away i a (far.symm ▸ b)
    exact (anchorContactsBase% Erdos556External.C8LongestAttachments.noSix)
      G f (by omega) once rim avoid away j b (far.symm ▸ a)
  by_cases eighteen : m=18
  · subst m
    by_contra fails
    change ¬G.neighbourCountOn f x≤6 at fails
    have yes := feasible 7 (by omega)
    rw [at18] at yes
    contradiction
  by_cases further : m=19 ∨ m=20
  · rw [outlet,if_neg eighteen,if_pos further]
    by_contra fails
    have yes := feasible 9 (by omega)
    rcases further with rfl|rfl
    · rw [at19] at yes
      contradiction
    rw [at20] at yes
    contradiction
  simpa [outlet,eighteen,further] using
    C8Order23Geometry.contact_bound G f lo once rim longest avoid away

#print axioms bound
end Erdos556External.C8AnchorContacts
