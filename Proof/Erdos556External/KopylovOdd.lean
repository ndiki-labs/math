module
import all Erdos556External.KopylovCore
import all Erdos556External.KopylovBudget

/-! Private #556, Christian Hissibini.
The exact odd-threshold Kopylov1977 upper bound used in
Furedi--Gunderson arXiv:1310.6766 equation(3). Full graph theorem,
arbitrary m>=2 and n>=2m+1. Saturation, degree core, its clique shape
and convexity are constructed/proved; none is a supplied premise.
This does not prove Brandt or the exact-cycle-free exterior bound.
-/
namespace Erdos556External.KopylovOdd

open RamseyC9 ThresholdSaturation KopylovCore KopylovBudget
set_option autoImplicit false

theorem kopylov_odd {n m : Nat} (G : Graph n) (two : 2 ≤ m) (large : 2*m+1 ≤ n)
    (connected : G.IsTwoConnected) (avoid : ¬ G.HasCycleAtLeast (2*m+1)) :
    G.edgeCount ≤ max (Nat.choose m 2+m*(n-m))
      (Nat.choose (2*m-1) 2+2*(n-2*m+1)) := by
  obtain ⟨H,sub,edgeMono,connectedH,avoidH,saturated⟩ :=
    exists_two_connected_saturated_extension G (by omega) connected avoid
  obtain ⟨core⟩ := H.exists_degreeCore m (List.finRange n) (List.nodup_finRange n)
  have bound : H.edgeCount ≤ max (value n m m) (value n (2*m-1) 2) := by
    by_cases empty : core.vertices=[]
    · have budget := core.refined_budget
      simp only [empty,Graph.edgeCountIn,List.length_nil,List.length_finRange,
        deletionBudget,Nat.add_zero,Nat.zero_add,H.edgeCountIn_finRange] at budget
      rw [deletion_budget_endpoint m n (by omega) (by omega)] at budget
      exact Nat.le_trans budget (Nat.le_max_left _ _)
    · obtain ⟨r,lower,upper,budget⟩ := nonempty_core_budget H two large connectedH saturated avoidH core empty
      exact Nat.le_trans budget (endpoint_budget m n r two large (by omega) upper)
  have remainder : n-(2*m-1)=n-2*m+1 := by omega
  simpa only [value,remainder] using Nat.le_trans edgeMono bound

#check kopylov_odd
#print axioms kopylov_odd

end Erdos556External.KopylovOdd
