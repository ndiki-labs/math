module
import all Erdos556External.AbsentSeedStructure
import all Erdos556External.EvenPrefixForest

/-! Private #556, Christian Hissibini. Exact normalized source seed:
one or three edges, precisely two compatible vertices. Intersections
between the two colour seeds need not be excluded. -/
namespace Erdos556External.NormalizedOddSeed
open Erdos556 Erdos556Splices EvenPrefixForest
set_option autoImplicit false

structure Data {N : Nat} (colour : EdgeColouring N) (c : Fin 3)
    (part : Fin N → Bool) (compatible : Bool) where
  vertices : List (Fin N)
  simple : Simple (fun x y => colour x y=c) vertices
  edges : Nat
  odd : edges=1 ∨ edges=3
  size : vertices.length=edges+1
  endpoints : EndpointPart part compatible vertices
  compatibleCount : (vertices.filter (fun x => decide (part x=compatible))).length=2

theorem from_source_seed {N : Nat} (colour : EdgeColouring N) (c : Fin 3)
    (part : Fin N → Bool) (compatible : Bool) (A host : List (Fin N))
    (inside : A⊆host) (exactClass : ∀ x∈host,part x=compatible ↔ x∈A)
    (seed : AbsentSeedStructure.Seed colour c A host) :
    ∃ data : Data colour c part compatible,data.vertices⊆host := by
  classical
  rcases seed with ⟨a,ha,b,hb,different,edge⟩|⟨a,ha,b,hb,x,hx,y,hy,xOut,yOut,simple⟩
  · have pa := (exactClass a (inside ha)).mpr ha
    have pb := (exactClass b (inside hb)).mpr hb
    let data : Data colour c part compatible := {
      vertices := [a,b]
      simple := ⟨by simp [different],.cons edge (.single b)⟩
      edges := 1
      odd := Or.inl rfl
      size := rfl
      endpoints := by
        intro z endpoint
        rcases endpoint with first|last
        · have equal : a=z := by simpa using first
          exact equal ▸ pa
        · have equal : b=z := by simpa using last
          exact equal ▸ pb
      compatibleCount := by simp [pa,pb] }
    refine ⟨data,?_⟩
    intro z hz
    have member : z=a ∨ z=b := by simpa [data] using hz
    rcases member with rfl|rfl
    · exact inside ha
    · exact inside hb
  · have pa := (exactClass a (inside ha)).mpr ha
    have pb := (exactClass b (inside hb)).mpr hb
    have px : part x≠compatible := fun same => xOut ((exactClass x hx).mp same)
    have py : part y≠compatible := fun same => yOut ((exactClass y hy).mp same)
    let data : Data colour c part compatible := {
      vertices := [a,x,y,b]
      simple := simple
      edges := 3
      odd := Or.inr rfl
      size := rfl
      endpoints := by
        intro z endpoint
        rcases endpoint with first|last
        · have equal : a=z := by simpa using first
          exact equal ▸ pa
        · have equal : b=z := by simpa using last
          exact equal ▸ pb
      compatibleCount := by simp [pa,pb,px,py] }
    refine ⟨data,?_⟩
    intro z hz
    have member : z=a ∨ z=x ∨ z=y ∨ z=b := by simpa [data] using hz
    rcases member with rfl|rfl|rfl|rfl
    · exact inside ha
    · exact hx
    · exact hy
    · exact inside hb

#print axioms Erdos556External.NormalizedOddSeed.from_source_seed
end Erdos556External.NormalizedOddSeed
