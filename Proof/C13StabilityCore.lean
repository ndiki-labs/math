module
import all C13StabilityOnColourBlocks
import all Erdos556External.KopylovCore

/-! Christian Hissibini, private. Narrow the two residual C13 cases
using the proved Kopylov core budget on the saturated graph. -/
namespace Erdos556External.C13StabilityCore

open RamseyC9 ThresholdSaturation
set_option autoImplicit false

theorem saturated_core_empty {n : Nat} (G : Graph n) (lower : 15≤n)
    (connected : G.IsTwoConnected) (saturated : Saturated G 13)
    (ceiling : ¬G.HasCycleAtLeast 13) (density : 5*n-12<G.edgeCount)
    (core : G.DegreeCore 6 (List.finRange n)) : core.vertices=[] := by
  by_contra nonempty
  obtain ⟨r,lo,hi,cap⟩ := KopylovCore.nonempty_core_budget (m:=6) G (by decide) (by omega)
    connected saturated ceiling core nonempty
  have values : r=8 ∨ r=9 ∨ r=10 ∨ r=11 := by omega
  rcases values with rfl|rfl|rfl|rfl
    <;> norm_num [Nat.choose] at cap
    <;> omega

#check saturated_core_empty
#print axioms saturated_core_empty
end Erdos556External.C13StabilityCore
