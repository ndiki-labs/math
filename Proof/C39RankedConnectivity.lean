module
import all Odd19LateRows
import all C39RankedProfileConnectivity

namespace Erdos556External.C39RankedConnectivity

open Erdos556 SimpleGraph RamseyC9
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem sameCeiling (s : Fin 154) :
    Odd19Ramp.fastCap 19 s.val = C39RankedProfileRows.ceiling s.val := by
  have check : ∀ j : Fin 154,
      Odd19Ramp.fastCap 19 j.val = C39RankedProfileRows.ceiling j.val := by decide +kernel
  exact check s

private theorem sameParameters (s : Fin 154) (late : 77≤s.val) :
    Odd19Ramp.minimumDegree 19 s.val = C39RankedProfileRows.degree s.val ∧
      Odd19LateRows.links s.val = C39RankedProfileRows.links s.val := by
  have check : ∀ j : Fin 154,77≤j.val →
      Odd19Ramp.minimumDegree 19 j.val = C39RankedProfileRows.degree j.val ∧
        Odd19LateRows.links j.val = C39RankedProfileRows.links j.val := by decide +kernel
  exact check s late

private theorem ceiling_eq {s : Nat} (top : s≤153) :
    Odd19Ramp.ceiling 19 s = C39RankedProfileRows.ceiling s := by
  rw [←Odd19Ramp.fastCap_eq (by decide : 19≤19) (by decide : 19≤19)]
  exact sameCeiling ⟨s,by omega⟩

theorem late :
    ∀ (colour : Erdos556.EdgeColouring 153) (sym : ∀ x y,colour x y=colour y x)
      (c : Fin 3), ¬MonochromaticCycle 39 colour →
    ∀ K : Odd19Ramp.Core 19 (colourGraph colour sym c), 77≤K.vertices.length →
    ∀ D : Set {v : Fin 153 // v∈K.vertices}, D.ncard<Odd19LateRows.links K.vertices.length →
      (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
        {v | v∈K.vertices}).induce Dᶜ).Connected := by
  intro colour sym c absence K late
  have params := sameParameters ⟨K.vertices.length,by have top := K.upper;omega⟩ late
  have avoid : ¬ExteriorBlockReduction.ContainsExact (colourGraph colour sym c) 39 := by
    rintro ⟨vertices,distinct,edges⟩
    exact absence ⟨vertices,distinct,c,fun i=>(edges i).2⟩
  have coreDegree (v : Fin 153) (hv : v∈K.vertices) :
      C39RankedProfileRows.degree K.vertices.length ≤ (colourGraph colour sym c).degreeIn K.vertices v := by
    rw [←params.1]
    exact K.minimum (by omega) v hv
  have coreProper (xs : List (Fin 153)) (once : xs.Nodup) (short : xs.length<K.vertices.length) :
      (colourGraph colour sym c).edgeCountIn xs ≤ C39RankedProfileRows.ceiling xs.length := by
    rw [←ceiling_eq (by have top := K.upper;omega)]
    exact K.proper xs once short
  have coreAbove : C39RankedProfileRows.ceiling K.vertices.length <
      (colourGraph colour sym c).edgeCountIn K.vertices := by
    rw [←ceiling_eq K.upper]
    exact K.above
  intro D few
  exact C39RankedProfileConnectivity.connected (colourGraph colour sym c) K.vertices K.distinct
    late K.upper coreDegree coreProper coreAbove avoid D (by rwa [←params.2])

#print axioms late
end Erdos556External.C39RankedConnectivity
