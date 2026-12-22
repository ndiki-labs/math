module
import all Erdos556.OddWindows
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find

/-! Private necessary support for the maximal-path D3 chain.
Christian Hissibini. This selector is not a separate scientific progress
unit; the composite graph/component theorem remains unproved. -/
namespace Erdos556External.LongestOutsidePath
open Erdos556.OddWindows
open scoped Classical
universe u
set_option autoImplicit false

private theorem length_bound {V:Type u} [Fintype V] {edge:V → V → Prop} {q:Nat}
    (Q:Path edge (q+1)):q ≤ Fintype.card V := by
  have count:=Fintype.card_le_of_injective Q.vertex Q.injective
  simp only [Fintype.card_fin] at count
  omega

/-- Finiteness recruits a real longest path in the full complement of P.
No maximal-path oracle or numerical upper bound is supplied as an input. -/
theorem exists_longest {V:Type u} [Fintype V] {edge:V → V → Prop} {p:Nat}
    (P:Path edge (p+1)) (initial:Path edge 3)
    (initialApart:∀i j,P.vertex i≠initial.vertex j):
    ∃q:Nat,2 ≤ q ∧ ∃Q:Path edge (q+1),
      (∀i j,P.vertex i≠Q.vertex j) ∧
      ∀r:Nat,∀R:Path edge (r+1),(∀i j,P.vertex i≠R.vertex j) → r ≤ q := by
  classical
  let allowed:Nat → Prop:=fun r=>2 ≤ r ∧ ∃R:Path edge (r+1),∀i j,P.vertex i≠R.vertex j
  have initialAllowed:allowed 2:=⟨by omega,initial,initialApart⟩
  have initialBound:2 ≤ Fintype.card V:=length_bound initial
  let q:=Nat.findGreatest allowed (Fintype.card V)
  have selected:allowed q:=Nat.findGreatest_spec initialBound initialAllowed
  obtain ⟨long,Q,apart⟩:=selected
  refine ⟨q,long,Q,apart,?_⟩
  intro r R fresh
  by_cases tiny:r < 2
  · omega
  · have permitted:allowed r:=⟨by omega,R,fresh⟩
    by_contra larger
    exact Nat.findGreatest_is_greatest (P:=allowed) (by omega) (length_bound R) permitted

#check exists_longest
#print axioms exists_longest
end Erdos556External.LongestOutsidePath
