module
import all C47AllConnectivity
import all C47RankedProfileConnectivity

namespace Erdos556External.C47RankedConnectivity

open Erdos556 SimpleGraph RamseyC9
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem sameCeiling (s : Fin 186) :
    Odd23Ramp.fastCap 23 s.val = C47RankedProfileRows.ceiling s.val := by
  have check : ∀ j : Fin 186,
      Odd23Ramp.fastCap 23 j.val = C47RankedProfileRows.ceiling j.val := by decide +kernel
  exact check s

private theorem sameParameters (s : Fin 186) (late : 96≤s.val) :
    Odd23Ramp.minimumDegree 23 s.val = C47RankedProfileRows.degree s.val ∧
      Odd23LateRows.links s.val = C47RankedProfileRows.links s.val := by
  have check : ∀ j : Fin 186,96≤j.val →
      Odd23Ramp.minimumDegree 23 j.val = C47RankedProfileRows.degree j.val ∧
        Odd23LateRows.links j.val = C47RankedProfileRows.links j.val := by decide +kernel
  exact check s late

private theorem ceiling_eq {s : Nat} (top : s≤185) :
    Odd23Ramp.ceiling 23 s = C47RankedProfileRows.ceiling s := by
  rw [←Odd23Ramp.fastCap_eq (by decide : 23≤23) (by decide : 23≤23)]
  exact sameCeiling ⟨s,by omega⟩

theorem late : C47AllConnectivity.Late := by
  intro colour sym c absence K late
  have params := sameParameters ⟨K.vertices.length,by have top := K.upper;omega⟩ late
  have avoid : ¬ExteriorBlockReduction.ContainsExact (colourGraph colour sym c) 47 := by
    rintro ⟨vertices,distinct,edges⟩
    exact absence ⟨vertices,distinct,c,fun i=>(edges i).2⟩
  have coreDegree (v : Fin 185) (hv : v∈K.vertices) :
      C47RankedProfileRows.degree K.vertices.length ≤ (colourGraph colour sym c).degreeIn K.vertices v := by
    rw [←params.1]
    exact K.minimum (by omega) v hv
  have coreProper (xs : List (Fin 185)) (once : xs.Nodup) (short : xs.length<K.vertices.length) :
      (colourGraph colour sym c).edgeCountIn xs ≤ C47RankedProfileRows.ceiling xs.length := by
    rw [←ceiling_eq (by have top := K.upper;omega)]
    exact K.proper xs once short
  have coreAbove : C47RankedProfileRows.ceiling K.vertices.length <
      (colourGraph colour sym c).edgeCountIn K.vertices := by
    rw [←ceiling_eq K.upper]
    exact K.above
  intro D few
  exact C47RankedProfileConnectivity.connected (colourGraph colour sym c) K.vertices K.distinct
    late K.upper coreDegree coreProper coreAbove avoid D (by rwa [←params.2])

theorem connected : TeamC47Assembly.Connectivity := C47AllConnectivity.connected late

#print axioms late
#print axioms connected
end Erdos556External.C47RankedConnectivity
