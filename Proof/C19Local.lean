module
import all C19Allowance
import all Erdos556External.KopylovOdd
import all Erdos556External.StrictQuarterCycles
namespace Erdos556External.C19Blocks

open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

private theorem complete_small : ∀ s : Fin 19,(edgePairs s.val).length=oddCap s.val := by
  decide +kernel

private theorem quarter_cap : ∀ s : Fin 74,s.val*s.val/4≤oddCap s.val := by
  decide +kernel

private theorem kopylov_cap : ∀ s : Fin 74,19≤s.val →
    max (Nat.choose 9 2+9*(s.val-9)) (Nat.choose 17 2+2*(s.val-18+1))≤oddCap s.val := by
  decide +kernel

theorem local_bound (s : Nat) (size : s≤73) (G : Graph s)
    (connected : G.IsTwoConnected) (avoid : ¬ContainsExact G 19) : G.edgeCount≤oddCap s := by
  by_cases tiny : s<19
  · have edgeCap : G.edgeCount≤(edgePairs s).length := by
      unfold Graph.edgeCount
      exact List.countP_le_length
    exact (complete_small ⟨s,tiny⟩) ▸ edgeCap
  by_contra! excessive
  let index : Fin 74 := ⟨s,by omega⟩
  have quarter : s*s/4≤oddCap s := quarter_cap index
  have dense : s*s<4*G.edgeCount := by omega
  have noLong : ¬G.HasCycleAtLeast 19 := fun actual=>
    avoid (StrictQuarterCycles.strict_quarter_cycle_interpolation G dense 19 (by decide) actual)
  have cap := Erdos556External.KopylovOdd.kopylov_odd (m:=9) G
    (by decide) (by omega) connected noLong
  exact (not_le_of_gt excessive) (cap.trans (kopylov_cap index (by change 19≤s;omega)))

#print axioms local_bound
end Erdos556External.C19Blocks
