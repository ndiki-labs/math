module
import all C17Allowance
import all Erdos556External.KopylovOdd
import all Erdos556External.StrictQuarterCycles
namespace Erdos556External.C17Blocks

open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

private theorem complete_small : ∀ s : Fin 17,(edgePairs s.val).length=oddCap s.val := by
  decide +kernel

private theorem quarter_cap : ∀ s : Fin 66,s.val*s.val/4≤oddCap s.val := by
  decide +kernel

private theorem kopylov_cap : ∀ s : Fin 66,17≤s.val →
    max (Nat.choose 8 2+8*(s.val-8)) (Nat.choose 15 2+2*(s.val-16+1))≤oddCap s.val := by
  decide +kernel

theorem local_bound (s : Nat) (size : s≤65) (G : Graph s)
    (connected : G.IsTwoConnected) (avoid : ¬ContainsExact G 17) : G.edgeCount≤oddCap s := by
  by_cases tiny : s<17
  · have edgeCap : G.edgeCount≤(edgePairs s).length := by
      unfold Graph.edgeCount
      exact List.countP_le_length
    exact (complete_small ⟨s,tiny⟩) ▸ edgeCap
  by_contra! excessive
  let index : Fin 66 := ⟨s,by omega⟩
  have quarter : s*s/4≤oddCap s := quarter_cap index
  have dense : s*s<4*G.edgeCount := by omega
  have noLong : ¬G.HasCycleAtLeast 17 := fun actual=>
    avoid (StrictQuarterCycles.strict_quarter_cycle_interpolation G dense 17 (by decide) actual)
  have cap := Erdos556External.KopylovOdd.kopylov_odd (m:=8) G
    (by decide) (by omega) connected noLong
  exact (not_le_of_gt excessive) (cap.trans (kopylov_cap index (by change 17≤s;omega)))

#print axioms local_bound
end Erdos556External.C17Blocks
