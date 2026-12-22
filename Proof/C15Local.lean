module
import all C15Allowance
import all Erdos556External.KopylovOdd
import all Erdos556External.StrictQuarterCycles
namespace Erdos556External.C15Blocks

open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

private theorem complete_small : ∀ s : Fin 15,(edgePairs s.val).length=oddCap s.val := by
  decide +kernel

private theorem quarter_cap : ∀ s : Fin 58,s.val*s.val/4≤oddCap s.val := by
  decide +kernel

private theorem kopylov_cap : ∀ s : Fin 58,15≤s.val →
    max (Nat.choose 7 2+7*(s.val-7)) (Nat.choose 13 2+2*(s.val-14+1))≤oddCap s.val := by
  decide +kernel

theorem local_bound (s : Nat) (size : s≤57) (G : Graph s)
    (connected : G.IsTwoConnected) (avoid : ¬ContainsExact G 15) : G.edgeCount≤oddCap s := by
  by_cases tiny : s<15
  · have edgeCap : G.edgeCount≤(edgePairs s).length := by
      unfold Graph.edgeCount
      exact List.countP_le_length
    exact (complete_small ⟨s,tiny⟩) ▸ edgeCap
  by_contra! excessive
  let index : Fin 58 := ⟨s,by omega⟩
  have quarter : s*s/4≤oddCap s := quarter_cap index
  have dense : s*s<4*G.edgeCount := by omega
  have noLong : ¬G.HasCycleAtLeast 15 := fun actual=>
    avoid (StrictQuarterCycles.strict_quarter_cycle_interpolation G dense 15 (by decide) actual)
  have cap := Erdos556External.KopylovOdd.kopylov_odd (m:=7) G
    (by decide) (by omega) connected noLong
  exact (not_le_of_gt excessive) (cap.trans (kopylov_cap index (by change 15≤s;omega)))

#print axioms local_bound
end Erdos556External.C15Blocks
