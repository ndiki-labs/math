module
import all C39RelaxedLayerStop
import all C39ShoreCaps
import all C39SaturatedBudget
import all C39StopProfiles

namespace Erdos556External.C39SecondStop

open Erdos556 RamseyC9 BipartiteLayerTransport ActualBipartiteLayers
open ExteriorPartitionBudget OddFixedLayerGrowth188 OddFixedActualLayerStop188 OddTwoCuts188
open OddCutBudgetArithmetic188
set_option autoImplicit false
set_option maxRecDepth 16384

def relaxed : C39RelaxedLayerStop.Profile :=
  ⟨19,3806,109,[87,98,105,109],C39StopProfiles.weaker_target_schedule,by decide,by decide,by decide +kernel⟩

theorem stop : OddFlexibleTwoCuts.StopFromDeparture 19 3806 := by
  intro colour sym c noCycle dense departure
  obtain ⟨S⟩ : Nonempty (C39RelaxedStop.Stop (m:=19) colour c) :=
    C39RelaxedLayerStop.from_initial relaxed colour sym c noCycle dense departure
  have mass := (exterior_partition S.sides S.distinct).length_eq
  change ((pool S.sides)++exterior S.sides).length=(List.finRange 153).length at mass
  simp only [List.length_append,List.length_finRange] at mass
  have reaches : 109≤(pool S.sides).length := S.enough
  by_cases full : 110≤(pool S.sides).length
  · exact ⟨⟨S.sides,S.lower,S.room,S.distinct,S.independent,S.paths,full,
      S.shoreLower,S.shoreUpper,S.few,by change 4*(exterior S.sides).length≤174;omega⟩⟩
  have exactExt : (exterior S.sides).length=44 := by omega
  obtain ⟨shore,outside⟩ := C39ShoreCaps.strong_shore_caps (by decide) colour sym c noCycle S
  obtain ⟨cut,excess,_⟩ := C39SaturatedBudget.from_actual_saturation (by decide) S.sides colour sym c
    noCycle S.distinct (by change 77≤(pool S.sides).length;omega) S.independent S.paths
    (S.room.trans (by decide)) (Nat.le_refl _) (fun i=>(shore i).trans (by decide))
    (by change 38≤(exterior S.sides).length;omega) S.few
  rw [exactExt] at excess
  change cut.excess=6 at excess
  have budget := cut.budget
  rw [excess,show cap 19 6=3795 by decide +kernel] at budget
  change 3806≤edges (m:=19) colour sym c at dense
  omega

#print axioms stop
end Erdos556External.C39SecondStop
