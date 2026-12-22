module
public meta import Lean.PrivateName
import all C8Hamilton26
import all C8Hamilton27
import all C8Hamilton28
import all C8Hamilton29
import all C8OrderTwentyFive

/-! Christian Hissibini, private. Common actual-graph consumer of the
four high Hamiltonian rim certificates. -/
namespace Erdos556External.C8HamiltonHighCaps
open Erdos556 RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

def budget (m : Nat) : Nat := ([115,119,123,135] : List Nat)[m-26]?.getD 0

theorem labelled {n m : Nat} (G : Graph n) (f : Fin m → Fin n) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1))) (lo : 26≤m) (hi : m≤29)
    (avoid : ¬ContainsExact G 8) : (G.induced f).edgeCount≤budget m := by
  have hAvoid : ¬ContainsExact (G.induced f) 8 :=
    fun h=>avoid (exact_cycle_of_induced G f once h)
  have cases : m=26 ∨ m=27 ∨ m=28 ∨ m=29 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact C8HamiltonPrune.cap26 (G.induced f) rim hAvoid
  · exact C8HamiltonPrune.cap27 (G.induced f) rim hAvoid
  · exact C8HamiltonPrune.cap28 (G.induced f) rim hAvoid
  exact C8HamiltonPrune.cap29 (G.induced f) rim hAvoid

macro "highRimSpanning%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8OrderTwentyOne h.getId))

theorem contains_of_hamiltonian {n : Nat} (G : Graph n) (f : Fin n → Fin n)
    (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (lo : 26≤n) (hi : n≤29) (dense : 4*n+20≤G.edgeCount) :
    ContainsExact G 8 := by
  by_contra absent
  have cap := labelled G f once rim lo hi absent
  rw [(highRimSpanning% Erdos556External.C8OrderTwentyOne.spanning_count) G f once] at cap
  have cases : n=26 ∨ n=27 ∨ n=28 ∨ n=29 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · change G.edgeCount≤115 at cap
    omega
  · change G.edgeCount≤119 at cap
    omega
  · change G.edgeCount≤123 at cap
    omega
  change G.edgeCount≤135 at cap
  omega

def TriangleNonspanning : Prop :=
  ∀ n (G : Graph n),26≤n → n≤29 → G.IsTwoConnected →
    (∀ x,5≤G.degreeIn (List.finRange n) x) → 4*n+20≤G.edgeCount →
    ContainsExact G 3 → ¬G.HasCycleAtLeast n → ContainsExact G 8

theorem ramsey_from_nonspanning_triangles (remaining : TriangleNonspanning) : RamseyProperty 8 29 := by
  apply C8OrderTwentyFive.ramsey_from_triangle26
  intro n G lo hi connected minimum dense triangle
  by_cases hamilton : G.HasCycleAtLeast n
  · obtain ⟨k,lower,f,once,rim⟩ := hamilton
    have cap : k≤n := VertexSubset.order_le ⟨k,f,once⟩
    have eq : k=n := by omega
    subst k
    exact contains_of_hamiltonian G f once rim lo hi dense
  exact remaining n G lo hi connected minimum dense triangle hamilton

#print axioms labelled
#print axioms contains_of_hamiltonian
#print axioms ramsey_from_nonspanning_triangles
end Erdos556External.C8HamiltonHighCaps
