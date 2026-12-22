module

import all EvenSeparatorInsertion
import all Erdos556External.EvenPaidSeparator
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Private Erdős #556 collaboration under Christian Hissibini.
Translate the charged missing edges on a real side into an improved paid cut. -/
namespace Erdos556External.EvenSeparatorDeficit

open RamseyC9 Finset Even47Numerics EvenSeparatorInsertion
open scoped BigOperators
set_option autoImplicit false

noncomputable def deficit {n : Nat} (G : Graph n) (A S : List (Fin n)) : Nat :=
  (EdgeDeficitBudget.missing G).edgeCountIn A+
    ∑ v∈S.toFinset,(missed G A.toFinset v).card

private theorem pairs_choose (s : Nat) : pairs s=Nat.choose s 2 := by
  unfold pairs
  have one := InitialHereditaryCore.choose_twice s
  omega

private theorem cross_deficit {n : Nat} (G : Graph n) (A : List (Fin n)) (once : A.Nodup)
    (v : Fin n) (off : v∉A) :
    (EdgeDeficitBudget.missing G).degreeIn A v=(missed G A.toFinset v).card := by
  classical
  unfold Graph.degreeIn
  rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup (once.filter _),
    List.toFinset_filter]
  congr 1
  ext u
  simp only [mem_filter,decide_eq_true_eq,missed_iff]
  constructor
  · intro h
    exact ⟨h.1,h.2.2⟩
  intro h
  exact ⟨h.1,fun eq=>off (eq ▸ List.mem_toFinset.mp h.1),h.2⟩

theorem ledger {n : Nat} (G : Graph n) (A S : List (Fin n)) (once : (A++S).Nodup) :
    deficit G A S+G.edgeCountIn (A++S)+pairs S.length=
      pairs (A++S).length+G.edgeCountIn S := by
  classical
  let D := EdgeDeficitBudget.missing G
  obtain ⟨onceA,onceS,apart⟩ := List.nodup_append.mp once
  have sum : (S.map (D.degreeIn A)).sum =
      ∑ v∈S.toFinset,(missed G A.toFinset v).card := by
    rw [←List.sum_toFinset (D.degreeIn A) onceS]
    apply Finset.sum_congr rfl
    intro v hs
    exact cross_deficit G A onceA v
      (fun hv=>apart v hv v (List.mem_toFinset.mp hs) rfl)
  have exactCount := D.edgeCountIn_append S A
  rw [D.edgeCountIn_perm (List.perm_append_comm (l₁:=S) (l₂:=A)),sum] at exactCount
  have inside := EdgeDeficitBudget.edges_partition G S onceS
  have whole := EdgeDeficitBudget.edges_partition G (A++S) once
  change G.edgeCountIn S+D.edgeCountIn S=Nat.choose S.length 2 at inside
  change G.edgeCountIn (A++S)+D.edgeCountIn (A++S)=Nat.choose (A++S).length 2 at whole
  unfold deficit
  change D.edgeCountIn A+(∑ v∈S.toFinset,(missed G A.toFinset v).card)+
    G.edgeCountIn (A++S)+pairs S.length = _
  rw [pairs_choose,pairs_choose]
  omega

theorem bound {n : Nat} (G : Graph n) (A S B : List (Fin n))
    (once : (A++S++B).Nodup) (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    {capB budget : Nat} (right : G.edgeCountIn (S++B)≤capB)
    (missing : budget<deficit G A S) :
    G.edgeCountIn (A++S++B)≤capB+pairs (A++S).length-pairs S.length-(budget+1) := by
  have side := ledger G A S (List.nodup_append.mp once).1
  have paid := SeparatorCreditActual.glued_two G A S B noCross
  omega

#print axioms ledger
#print axioms bound
end Erdos556External.EvenSeparatorDeficit
