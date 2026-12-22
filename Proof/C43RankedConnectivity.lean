module
import all Odd21LateRows
import all C43RankedProfileConnectivity

namespace Erdos556External.C43RankedConnectivity

open Erdos556 SimpleGraph RamseyC9
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem sameCeiling (s : Fin 170) :
    Odd21Ramp.fastCap 21 s.val = C43RankedProfileRows.ceiling s.val := by
  have check : ∀ j : Fin 170,
      Odd21Ramp.fastCap 21 j.val = C43RankedProfileRows.ceiling j.val := by decide +kernel
  exact check s

private theorem sameParameters (s : Fin 170) (late : 87≤s.val) :
    Odd21Ramp.minimumDegree 21 s.val = C43RankedProfileRows.degree s.val ∧
      Odd21LateRows.links s.val = C43RankedProfileRows.links s.val := by
  have check : ∀ j : Fin 170,87≤j.val →
      Odd21Ramp.minimumDegree 21 j.val = C43RankedProfileRows.degree j.val ∧
        Odd21LateRows.links j.val = C43RankedProfileRows.links j.val := by decide +kernel
  exact check s late

private theorem ceiling_eq {s : Nat} (top : s≤169) :
    Odd21Ramp.ceiling 21 s = C43RankedProfileRows.ceiling s := by
  rw [←Odd21Ramp.fastCap_eq (by decide : 21≤21) (by decide : 21≤21)]
  exact sameCeiling ⟨s,by omega⟩

theorem late :
    ∀ (colour : Erdos556.EdgeColouring 169) (sym : ∀ x y,colour x y=colour y x)
      (c : Fin 3), ¬MonochromaticCycle 43 colour →
    ∀ K : Odd21Ramp.Core 21 (colourGraph colour sym c), 87≤K.vertices.length →
    ∀ D : Set {v : Fin 169 // v∈K.vertices}, D.ncard<Odd21LateRows.links K.vertices.length →
      (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
        {v | v∈K.vertices}).induce Dᶜ).Connected := by
  intro colour sym c absence K late
  have params := sameParameters ⟨K.vertices.length,by have top := K.upper;omega⟩ late
  have avoid : ¬ExteriorBlockReduction.ContainsExact (colourGraph colour sym c) 43 := by
    rintro ⟨vertices,distinct,edges⟩
    exact absence ⟨vertices,distinct,c,fun i=>(edges i).2⟩
  have coreDegree (v : Fin 169) (hv : v∈K.vertices) :
      C43RankedProfileRows.degree K.vertices.length ≤ (colourGraph colour sym c).degreeIn K.vertices v := by
    rw [←params.1]
    exact K.minimum (by omega) v hv
  have coreProper (xs : List (Fin 169)) (once : xs.Nodup) (short : xs.length<K.vertices.length) :
      (colourGraph colour sym c).edgeCountIn xs ≤ C43RankedProfileRows.ceiling xs.length := by
    rw [←ceiling_eq (by have top := K.upper;omega)]
    exact K.proper xs once short
  have coreAbove : C43RankedProfileRows.ceiling K.vertices.length <
      (colourGraph colour sym c).edgeCountIn K.vertices := by
    rw [←ceiling_eq K.upper]
    exact K.above
  intro D few
  exact C43RankedProfileConnectivity.connected (colourGraph colour sym c) K.vertices K.distinct
    late K.upper coreDegree coreProper coreAbove avoid D (by rwa [←params.2])

#print axioms late
end Erdos556External.C43RankedConnectivity
