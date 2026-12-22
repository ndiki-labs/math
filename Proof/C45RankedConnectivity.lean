module
import all C45AllConnectivity
import all C45RankedProfileConnectivity

namespace Erdos556External.C45RankedConnectivity

open Erdos556 SimpleGraph RamseyC9
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem sameCeiling (s : Fin 178) :
    Odd22Ramp.fastCap 22 s.val = C45RankedProfileRows.ceiling s.val := by
  have check : ∀ j : Fin 178,
      Odd22Ramp.fastCap 22 j.val = C45RankedProfileRows.ceiling j.val := by decide +kernel
  exact check s

private theorem sameParameters (s : Fin 178) (late : 92≤s.val) :
    Odd22Ramp.minimumDegree 22 s.val = C45RankedProfileRows.degree s.val ∧
      Odd22LateRows.links s.val = C45RankedProfileRows.links s.val := by
  have check : ∀ j : Fin 178,92≤j.val →
      Odd22Ramp.minimumDegree 22 j.val = C45RankedProfileRows.degree j.val ∧
        Odd22LateRows.links j.val = C45RankedProfileRows.links j.val := by decide +kernel
  exact check s late

private theorem ceiling_eq {s : Nat} (top : s≤177) :
    Odd22Ramp.ceiling 22 s = C45RankedProfileRows.ceiling s := by
  rw [←Odd22Ramp.fastCap_eq (by decide : 22≤22) (by decide : 22≤22)]
  exact sameCeiling ⟨s,by omega⟩

theorem late : C45AllConnectivity.Late := by
  intro colour sym c absence K late
  have params := sameParameters ⟨K.vertices.length,by have top := K.upper;omega⟩ late
  have avoid : ¬ExteriorBlockReduction.ContainsExact (colourGraph colour sym c) 45 := by
    rintro ⟨vertices,distinct,edges⟩
    exact absence ⟨vertices,distinct,c,fun i=>(edges i).2⟩
  have coreDegree (v : Fin 177) (hv : v∈K.vertices) :
      C45RankedProfileRows.degree K.vertices.length ≤ (colourGraph colour sym c).degreeIn K.vertices v := by
    rw [←params.1]
    exact K.minimum (by omega) v hv
  have coreProper (xs : List (Fin 177)) (once : xs.Nodup) (short : xs.length<K.vertices.length) :
      (colourGraph colour sym c).edgeCountIn xs ≤ C45RankedProfileRows.ceiling xs.length := by
    rw [←ceiling_eq (by have top := K.upper;omega)]
    exact K.proper xs once short
  have coreAbove : C45RankedProfileRows.ceiling K.vertices.length <
      (colourGraph colour sym c).edgeCountIn K.vertices := by
    rw [←ceiling_eq K.upper]
    exact K.above
  intro D few
  exact C45RankedProfileConnectivity.connected (colourGraph colour sym c) K.vertices K.distinct
    late K.upper coreDegree coreProper coreAbove avoid D (by rwa [←params.2])

#print axioms late
end Erdos556External.C45RankedConnectivity
