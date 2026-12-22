module
import all TeamC51Assembly
import all C51RankedProfileConnectivity

namespace Erdos556External.TeamC51RankedConnectivity

open Erdos556 SimpleGraph RamseyC9
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem sameCeiling (s : Fin 202) :
    Odd25Ramp.fastCap 25 s.val = C51RankedProfileRows.ceiling s.val := by
  have check : ∀ j : Fin 202,
      Odd25Ramp.fastCap 25 j.val = C51RankedProfileRows.ceiling j.val := by decide +kernel
  exact check s

private theorem sameParameters (s : Fin 202) (late : 104≤s.val) :
    Odd25Ramp.minimumDegree 25 s.val = C51RankedProfileRows.degree s.val ∧
      Odd25LateRows.links s.val = C51RankedProfileRows.links s.val := by
  have check : ∀ j : Fin 202,104≤j.val →
      Odd25Ramp.minimumDegree 25 j.val = C51RankedProfileRows.degree j.val ∧
        Odd25LateRows.links j.val = C51RankedProfileRows.links j.val := by decide +kernel
  exact check s late

private theorem ceiling_eq {s : Nat} (top : s≤201) :
    Odd25Ramp.ceiling 25 s = C51RankedProfileRows.ceiling s := by
  rw [←Odd25Ramp.fastCap_eq (by decide : 25≤25) (by decide : 25≤25)]
  exact sameCeiling ⟨s,by omega⟩

theorem connected : TeamC51Assembly.LateConnectivity := by
  intro colour sym c absence K late
  have params := sameParameters ⟨K.vertices.length,by have top := K.upper;omega⟩ late
  have avoid : ¬ExteriorBlockReduction.ContainsExact (colourGraph colour sym c) 51 := by
    rintro ⟨vertices,distinct,edges⟩
    exact absence ⟨vertices,distinct,c,fun i=>(edges i).2⟩
  have coreDegree (v : Fin 201) (hv : v∈K.vertices) :
      C51RankedProfileRows.degree K.vertices.length ≤ (colourGraph colour sym c).degreeIn K.vertices v := by
    rw [←params.1]
    exact K.minimum (by omega) v hv
  have coreProper (xs : List (Fin 201)) (once : xs.Nodup) (short : xs.length<K.vertices.length) :
      (colourGraph colour sym c).edgeCountIn xs ≤ C51RankedProfileRows.ceiling xs.length := by
    rw [←ceiling_eq (by have top := K.upper;omega)]
    exact K.proper xs once short
  have coreAbove : C51RankedProfileRows.ceiling K.vertices.length <
      (colourGraph colour sym c).edgeCountIn K.vertices := by
    rw [←ceiling_eq K.upper]
    exact K.above
  intro D few
  exact C51RankedProfileConnectivity.connected (colourGraph colour sym c) K.vertices K.distinct
    late K.upper coreDegree coreProper coreAbove avoid D (by rwa [←params.2])

#print axioms connected
end Erdos556External.TeamC51RankedConnectivity
