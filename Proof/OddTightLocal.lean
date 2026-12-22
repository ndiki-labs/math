module
import all OddTightAllowance
import all Erdos556External.KopylovOdd
import all Erdos556External.StrictQuarterCycles
import all Erdos556External.InitialHereditaryCore
namespace Erdos556External.OddTightBlocks
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

theorem local_bound {m : Nat} (lo : 10≤m) {s : Nat} (G : Graph s)
    (connected : G.IsTwoConnected) (avoid : ¬ContainsExact G (2*m+1)) :
    G.edgeCount≤oddCap m s := by
  unfold oddCap
  split
  · have complete := InitialHereditaryCore.complete_bound G (List.finRange s)
    rw [Graph.edgeCountIn_finRange,List.length_finRange] at complete
    exact complete
  by_contra! excessive
  have quarter : s*s/4<G.edgeCount := lt_of_le_of_lt (le_max_left _ _) excessive
  have dense : s*s<4*G.edgeCount := by omega
  have noLong : ¬G.HasCycleAtLeast (2*m+1) := fun actual=>
    avoid (StrictQuarterCycles.strict_quarter_cycle_interpolation G dense (2*m+1) (by omega) actual)
  have bound := KopylovOdd.kopylov_odd (m:=m) G (by omega) (by omega) connected noLong
  exact (not_le_of_gt excessive) (bound.trans (le_max_right _ _))

#print axioms local_bound
end Erdos556External.OddTightBlocks
