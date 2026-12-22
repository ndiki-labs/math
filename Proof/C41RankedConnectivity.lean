module
import all Odd20LateRows
import all C41RankedProfileConnectivity

namespace Erdos556External.C41RankedConnectivity

open Erdos556 SimpleGraph RamseyC9
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem sameCeiling (s : Fin 162) :
    Odd20Ramp.fastCap 20 s.val = C41RankedProfileRows.ceiling s.val := by
  have check : ∀ j : Fin 162,
      Odd20Ramp.fastCap 20 j.val = C41RankedProfileRows.ceiling j.val := by decide +kernel
  exact check s

private theorem sameParameters (s : Fin 162) (late : 81≤s.val) :
    Odd20Ramp.minimumDegree 20 s.val = C41RankedProfileRows.degree s.val ∧
      Odd20LateRows.links s.val = C41RankedProfileRows.links s.val := by
  have check : ∀ j : Fin 162,81≤j.val →
      Odd20Ramp.minimumDegree 20 j.val = C41RankedProfileRows.degree j.val ∧
        Odd20LateRows.links j.val = C41RankedProfileRows.links j.val := by decide +kernel
  exact check s late

private theorem ceiling_eq {s : Nat} (top : s≤161) :
    Odd20Ramp.ceiling 20 s = C41RankedProfileRows.ceiling s := by
  rw [←Odd20Ramp.fastCap_eq (by decide : 20≤20) (by decide : 20≤20)]
  exact sameCeiling ⟨s,by omega⟩

theorem late :
    ∀ (colour : Erdos556.EdgeColouring 161) (sym : ∀ x y,colour x y=colour y x)
      (c : Fin 3), ¬MonochromaticCycle 41 colour →
    ∀ K : Odd20Ramp.Core 20 (colourGraph colour sym c), 81≤K.vertices.length →
    ∀ D : Set {v : Fin 161 // v∈K.vertices}, D.ncard<Odd20LateRows.links K.vertices.length →
      (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
        {v | v∈K.vertices}).induce Dᶜ).Connected := by
  intro colour sym c absence K late
  have params := sameParameters ⟨K.vertices.length,by have top := K.upper;omega⟩ late
  have avoid : ¬ExteriorBlockReduction.ContainsExact (colourGraph colour sym c) 41 := by
    rintro ⟨vertices,distinct,edges⟩
    exact absence ⟨vertices,distinct,c,fun i=>(edges i).2⟩
  have coreDegree (v : Fin 161) (hv : v∈K.vertices) :
      C41RankedProfileRows.degree K.vertices.length ≤ (colourGraph colour sym c).degreeIn K.vertices v := by
    rw [←params.1]
    exact K.minimum (by omega) v hv
  have coreProper (xs : List (Fin 161)) (once : xs.Nodup) (short : xs.length<K.vertices.length) :
      (colourGraph colour sym c).edgeCountIn xs ≤ C41RankedProfileRows.ceiling xs.length := by
    rw [←ceiling_eq (by have top := K.upper;omega)]
    exact K.proper xs once short
  have coreAbove : C41RankedProfileRows.ceiling K.vertices.length <
      (colourGraph colour sym c).edgeCountIn K.vertices := by
    rw [←ceiling_eq K.upper]
    exact K.above
  intro D few
  exact C41RankedProfileConnectivity.connected (colourGraph colour sym c) K.vertices K.distinct
    late K.upper coreDegree coreProper coreAbove avoid D (by rwa [←params.2])

#print axioms late
end Erdos556External.C41RankedConnectivity
