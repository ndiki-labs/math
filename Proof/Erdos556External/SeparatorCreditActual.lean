module
import all Erdos556External.SeparatorCreditArithmetic
import all Erdos556External.EdgeDeficitBudget
import all Erdos556External.EvenThreeGroups

/-! Christian Hissibini, private. Count a real separator only once.
The saved edges are certified in the original graph, with actual
anticomplete sides and the same cut on both or all three unions. -/
namespace Erdos556External.SeparatorCreditActual

open RamseyC9
open SeparatorCreditArithmetic
set_option autoImplicit false

theorem glued_two {N : Nat} (G : Graph N) (A S B : List (Fin N))
    (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y) :
    G.edgeCountIn (A++S++B)+G.edgeCountIn S=G.edgeCountIn (A++S)+G.edgeCountIn (S++B) := by
  have rows : (A.map (G.degreeIn (S++B))).sum=(A.map (G.degreeIn S)).sum := by
    congr 1
    apply List.map_congr_left
    intro x hx
    rw [G.degreeIn_append,CutEdgeBudget.degree_zero G B x (noCross x hx),Nat.add_zero]
  have full := G.edgeCountIn_append A (S++B)
  rw [rows,←List.append_assoc] at full
  have first := G.edgeCountIn_append A S
  omega

theorem glued_three {N : Nat} {G : Graph N} {host : List (Fin N)}
    (P : EvenThreeGroups.Groups G host) :
    G.edgeCountIn host+2*G.edgeCountIn P.removed=
      G.edgeCountIn (P.first++P.removed)+G.edgeCountIn (P.middle++P.removed)+
        G.edgeCountIn (P.removed++P.last) := by
  have first := glued_two G P.first P.removed (P.middle++P.last) (by
    intro x hx y hy
    rcases List.mem_append.mp hy with middle | last
    · exact P.first_middle x hx y middle
    exact P.first_last x hx y last)
  rw [G.edgeCountIn_perm P.complete] at first
  have second := glued_two G P.middle P.removed P.last P.middle_last
  have swap : (P.middle++P.removed).Perm (P.removed++P.middle) := List.perm_append_comm
  have rearranged : (P.middle++P.removed++P.last).Perm (P.removed++(P.middle++P.last)) := by
    simpa only [List.append_assoc] using swap.append_right P.last
  rw [G.edgeCountIn_perm rearranged] at second
  omega

def sizeCredit (m size cut heritage : Nat) : Nat :=
  if size≤2*m+1 then
    credit (Nat.choose cut 2) (Nat.choose size 2) heritage
  else 0

theorem paid_side {N m : Nat} (G : Graph N) {core side : List (Fin N)}
    (once : side.Nodup) (inside : core.Sublist side) {hereditary : Nat}
    (bound : G.edgeCountIn side≤hereditary) :
    G.edgeCountIn side+sizeCredit m side.length core.length hereditary≤hereditary+G.edgeCountIn core := by
  by_cases small : side.length≤2*m+1
  · rw [sizeCredit,if_pos small]
    have smaller := EdgeDeficitBudget.edges_partition G core (List.Nodup.sublist inside once)
    have larger := EdgeDeficitBudget.edges_partition G side once
    have retained := EdgeDeficitBudget.sublist_edges (EdgeDeficitBudget.missing G) inside
    exact lift_credit bound (by omega)
  rw [sizeCredit,if_neg small,Nat.add_zero]
  exact bound.trans (Nat.le_add_right _ _)

theorem three_with_credits {N m : Nat} {G : Graph N} {host : List (Fin N)}
    (P : EvenThreeGroups.Groups G host) (once : host.Nodup)
    {capA capB capW : Nat}
    (aBound : G.edgeCountIn (P.first++P.removed)≤capA)
    (bBound : G.edgeCountIn (P.middle++P.removed)≤capB)
    (wBound : G.edgeCountIn (P.removed++P.last)≤capW) :
    G.edgeCountIn host+sizeCredit m (P.first++P.removed).length P.removed.length capA+
      sizeCredit m (P.middle++P.removed).length P.removed.length capB≤capA+capB+capW := by
  obtain ⟨aOnce,bOnce,_⟩ := EvenThreeGroups.distinct_lists P once
  have aIn : P.removed.Sublist (P.first++P.removed) := List.sublist_append_right _ _
  have bIn : P.removed.Sublist (P.middle++P.removed) := List.sublist_append_right _ _
  exact three (glued_three P) (paid_side G aOnce aIn aBound) (paid_side G bOnce bIn bBound) wBound

#print axioms glued_two
#print axioms three_with_credits

end Erdos556External.SeparatorCreditActual
