module
import all TeamC49Assembly
import all C49RankedProfileConnectivity

namespace Erdos556External.TeamC49RankedConnectivity

open Erdos556 SimpleGraph RamseyC9
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem sameCeiling (s : Fin 194) :
    Odd24Ramp.fastCap 24 s.val = C49RankedProfileRows.ceiling s.val := by
  have check : ∀ j : Fin 194,
      Odd24Ramp.fastCap 24 j.val = C49RankedProfileRows.ceiling j.val := by decide +kernel
  exact check s

private theorem sameParameters (s : Fin 194) (late : 100≤s.val) :
    Odd24Ramp.minimumDegree 24 s.val = C49RankedProfileRows.degree s.val ∧
      Odd24LateRows.links s.val = C49RankedProfileRows.links s.val := by
  have check : ∀ j : Fin 194,100≤j.val →
      Odd24Ramp.minimumDegree 24 j.val = C49RankedProfileRows.degree j.val ∧
        Odd24LateRows.links j.val = C49RankedProfileRows.links j.val := by decide +kernel
  exact check s late

private theorem ceiling_eq {s : Nat} (top : s≤193) :
    Odd24Ramp.ceiling 24 s = C49RankedProfileRows.ceiling s := by
  rw [←Odd24Ramp.fastCap_eq (by decide : 24≤24) (by decide : 24≤24)]
  exact sameCeiling ⟨s,by omega⟩

theorem connected : TeamC49Assembly.LateConnectivity := by
  intro colour sym c absence K late
  have params := sameParameters ⟨K.vertices.length,by have top := K.upper;omega⟩ late
  have avoid : ¬ExteriorBlockReduction.ContainsExact (colourGraph colour sym c) 49 := by
    rintro ⟨vertices,distinct,edges⟩
    exact absence ⟨vertices,distinct,c,fun i=>(edges i).2⟩
  have coreDegree (v : Fin 193) (hv : v∈K.vertices) :
      C49RankedProfileRows.degree K.vertices.length ≤ (colourGraph colour sym c).degreeIn K.vertices v := by
    rw [←params.1]
    exact K.minimum (by omega) v hv
  have coreProper (xs : List (Fin 193)) (once : xs.Nodup) (short : xs.length<K.vertices.length) :
      (colourGraph colour sym c).edgeCountIn xs ≤ C49RankedProfileRows.ceiling xs.length := by
    rw [←ceiling_eq (by have top := K.upper;omega)]
    exact K.proper xs once short
  have coreAbove : C49RankedProfileRows.ceiling K.vertices.length <
      (colourGraph colour sym c).edgeCountIn K.vertices := by
    rw [←ceiling_eq K.upper]
    exact K.above
  intro D few
  exact C49RankedProfileConnectivity.connected (colourGraph colour sym c) K.vertices K.distinct
    late K.upper coreDegree coreProper coreAbove avoid D (by rwa [←params.2])

#print axioms connected
end Erdos556External.TeamC49RankedConnectivity
