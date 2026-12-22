module
import all Odd18LateRows
import all C37RankedProfileConnectivity

namespace Erdos556External.C37RankedConnectivity

open Erdos556 SimpleGraph RamseyC9
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem sameCeiling (s : Fin 146) :
    Odd18Ramp.fastCap 18 s.val = C37RankedProfileRows.ceiling s.val := by
  have check : ∀ j : Fin 146,
      Odd18Ramp.fastCap 18 j.val = C37RankedProfileRows.ceiling j.val := by decide +kernel
  exact check s

private theorem sameParameters (s : Fin 146) (late : 73≤s.val) :
    Odd18Ramp.minimumDegree 18 s.val = C37RankedProfileRows.degree s.val ∧
      Odd18LateRows.links s.val = C37RankedProfileRows.links s.val := by
  have check : ∀ j : Fin 146,73≤j.val →
      Odd18Ramp.minimumDegree 18 j.val = C37RankedProfileRows.degree j.val ∧
        Odd18LateRows.links j.val = C37RankedProfileRows.links j.val := by decide +kernel
  exact check s late

private theorem ceiling_eq {s : Nat} (top : s≤145) :
    Odd18Ramp.ceiling 18 s = C37RankedProfileRows.ceiling s := by
  rw [←Odd18Ramp.fastCap_eq (by decide : 18≤18) (by decide : 18≤18)]
  exact sameCeiling ⟨s,by omega⟩

theorem late :
    ∀ (colour : Erdos556.EdgeColouring 145) (sym : ∀ x y,colour x y=colour y x)
      (c : Fin 3), ¬MonochromaticCycle 37 colour →
    ∀ K : Odd18Ramp.Core 18 (colourGraph colour sym c), 73≤K.vertices.length →
    ∀ D : Set {v : Fin 145 // v∈K.vertices}, D.ncard<Odd18LateRows.links K.vertices.length →
      (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
        {v | v∈K.vertices}).induce Dᶜ).Connected := by
  intro colour sym c absence K late
  have params := sameParameters ⟨K.vertices.length,by have top := K.upper;omega⟩ late
  have avoid : ¬ExteriorBlockReduction.ContainsExact (colourGraph colour sym c) 37 := by
    rintro ⟨vertices,distinct,edges⟩
    exact absence ⟨vertices,distinct,c,fun i=>(edges i).2⟩
  have coreDegree (v : Fin 145) (hv : v∈K.vertices) :
      C37RankedProfileRows.degree K.vertices.length ≤ (colourGraph colour sym c).degreeIn K.vertices v := by
    rw [←params.1]
    exact K.minimum (by omega) v hv
  have coreProper (xs : List (Fin 145)) (once : xs.Nodup) (short : xs.length<K.vertices.length) :
      (colourGraph colour sym c).edgeCountIn xs ≤ C37RankedProfileRows.ceiling xs.length := by
    rw [←ceiling_eq (by have top := K.upper;omega)]
    exact K.proper xs once short
  have coreAbove : C37RankedProfileRows.ceiling K.vertices.length <
      (colourGraph colour sym c).edgeCountIn K.vertices := by
    rw [←ceiling_eq K.upper]
    exact K.above
  intro D few
  exact C37RankedProfileConnectivity.connected (colourGraph colour sym c) K.vertices K.distinct
    late K.upper coreDegree coreProper coreAbove avoid D (by rwa [←params.2])

#print axioms late
end Erdos556External.C37RankedConnectivity
