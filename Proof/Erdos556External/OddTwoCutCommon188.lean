module
import all Erdos556External.OddFixedActualLayerStop188
import all Erdos556External.OddSaturatedBudget188
import all Erdos556External.OddTwoCuts188

/-! Christian Hissibini, private. The common stopping threshold is enough
for the two-cut contradiction. Only the fixed-ramp departure and the
upper shore sizes of the stable cut remain as graph premises. -/
namespace Erdos556External.OddTwoCutCommon188

open Erdos556 RamseyC9 OddCutGeometry188 OddCutBudgetArithmetic188
open OddTwoCuts188 OddFixedLayerGrowth188 OddFixedActualLayerStop188
open BipartiteLayerTransport ActualBipartiteLayers
set_option autoImplicit false

theorem ramsey_of_common_cuts {m : Nat} (large : 188≤m)
    (recruit : ∀ (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y, colour x y=colour y x)
      (c : Fin 3), ¬ MonochromaticCycle (2*m+1) colour →
      medium m≤edges colour sym c →
        ∃ cut : SaturatedCut colour sym c, 4*cut.excess≤m+3) :
    RamseyProperty (2*m+1) (8*m+1) :=
  OddTwoCuts188.ramsey_of_common_cuts (by omega) recruit

/-- The two remaining graph premises act on the actual fixed-ramp core
and on the actual stopped bipartition. There is no supplied numeric walk. -/
theorem ramsey_of_departure_and_shore_caps {m : Nat} (large : 188≤m)
    (departure : ∀ (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
      (c : Fin 3), ¬ MonochromaticCycle (2*m+1) colour →
      VariableHereditaryCore.Core m 22 colour sym c →
        VariableInitialPaths.InitialData (m:=m) colour c)
    (shoreCaps : ∀ (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
      (c : Fin 3), ¬ MonochromaticCycle (2*m+1) colour →
      ∀ S : Stop colour c, (∀ i,(S.sides i).length≤3*m+1) ∧ 2*m≤(exterior S.sides).length) :
    RamseyProperty (2*m+1) (8*m+1) := by
  apply ramsey_of_common_cuts large
  intro colour sym c absence density
  obtain ⟨core⟩ := OddFixedRamp188.recruit (by omega) colour sym c absence
    ((OddFixedRamp188.medium_excess m large).trans_le density)
  obtain ⟨S⟩ := from_initial (by omega) colour sym c absence density (departure colour sym c absence core)
  have ⟨upper,rest⟩ := shoreCaps colour sym c absence S
  have largeSide := S.enough
  have initialOrder : 4*m+1≤(pool S.sides).length := by unfold sharedTarget at largeSide;omega
  obtain ⟨cut,exactExcess⟩ := OddSaturatedBudget188.from_actual_saturation (by omega) S.sides colour sym c
    absence S.distinct initialOrder S.independent S.paths (by have room := S.room;omega)
    (Nat.le_refl _) upper rest S.few
  have restSize := S.smallRest
  exact ⟨cut,by omega⟩

#print axioms ramsey_of_common_cuts
#print axioms ramsey_of_departure_and_shore_caps

end Erdos556External.OddTwoCutCommon188
