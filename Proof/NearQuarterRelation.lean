module
import all NearQuarterCycleDescent

namespace Erdos556External.NearQuarterRelation

open C12ShortCircumference (relation)
open NearQuarterCycleDescent (HamiltonianInput)
set_option autoImplicit false

private noncomputable def view {n : Nat} (G : RamseyC9.Graph n) : RamseyC12.Graph n := by
  classical
  exact ⟨fun a b => decide (G.Adj a b),
    fun a b => by
      have iff : G.Adj a b ↔ G.Adj b a := ⟨G.symmetric, G.symmetric⟩
      rw [iff],
    fun a => decide_eq_false (G.loopless a)⟩

private theorem relation_view {n : Nat} (G : RamseyC9.Graph n) : relation (view G) = G := by
  classical
  cases G with
  | mk Adj symmetric loopless =>
    unfold relation view
    congr 1
    funext a b
    exact decide_eq_true_eq

private theorem edge_count_agrees {n : Nat} (G : RamseyC12.Graph n) (xs : List (Fin n)) :
    (relation G).edgeCountIn xs = G.edgeCountIn xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (relation G).degreeIn xs x + (relation G).edgeCountIn xs =
      G.degreeIn xs x + G.edgeCountIn xs
    rw [ih]
    congr 1
    apply List.countP_congr
    intro y _
    cases edge : G.adj x y <;> simp [C12ShortCircumference.relation, edge]

theorem cycle {n k : Nat} (atLeast : 3 ≤ k) (hamiltonian : HamiltonianInput k) (G : RamseyC9.Graph n)
    (odd : ¬ G.Bipartite) (dense : (n-1)*(n-1)+4 < 4*G.edgeCount)
    (long : G.HasCycleAtLeast k) : G.HasCycleLength k := by
  let H := view G
  have related : relation H = G := relation_view G
  have edges := edge_count_agrees H (List.finRange n)
  rw [related, G.edgeCountIn_finRange, H.edgeCountIn_finRange] at edges
  have liftedDensity : (n-1)*(n-1)+4 < 4*H.edgeCount := by rw [← edges]; exact dense
  have liftedOdd : ¬ (relation H).Bipartite := by rw [related]; exact odd
  have liftedLong : ∃ l, k ≤ l ∧ H.ContainsCycle l := by
    obtain ⟨l, large, exactCycle⟩ := long
    refine ⟨l, large, (C12RimSplice.exact_iff H).mp ?_⟩
    rwa [related]
  have exactCycle := NearQuarterCycleDescent.exact atLeast hamiltonian H liftedOdd liftedDensity liftedLong
  have transported := (C12RimSplice.exact_iff H).mpr exactCycle
  rwa [related] at transported

theorem at_first_order {m n : Nat} (given : n = 4*m+1) (positive : 1 ≤ m)
    (hamiltonian : HamiltonianInput (2*m+1)) (G : RamseyC9.Graph n)
    (dense : 4*m*m+2 ≤ G.edgeCount) (odd : ¬ G.Bipartite)
    (long : G.HasCycleAtLeast (2*m+1)) : G.HasCycleLength (2*m+1) := by
  have threshold : (n-1)*(n-1)+4 < 4*G.edgeCount := by
    have normalized : (n-1)*(n-1) = 4*(4*m*m) := by
      rw [given, Nat.add_sub_cancel]
      ring
    omega
  exact cycle (by omega) hamiltonian G odd threshold long

#print axioms cycle
#print axioms at_first_order
end Erdos556External.NearQuarterRelation
