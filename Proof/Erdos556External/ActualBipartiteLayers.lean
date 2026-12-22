module
import all Erdos556External.SaturatedExterior
import all Erdos556External.BipartiteLayers

/-! Private #556, Christian Hissibini.
r85 IMPAIRS-REDUCTION-COUCHES.md: add ALL exterior multiple-attachment
vertices to the opposite side. This recruits the actual layers, rather
than taking their additions/attachments as inputs. Initial paths, the
density/extremal growth estimate and the layer budget remain upstream.
-/
namespace Erdos556External.ActualBipartiteLayers

open Erdos556 BipartiteLayerTransport SaturatedExterior

noncomputable def exterior {N : Nat} (sides : Bool → List (Fin N)) :=
  DistinctRepresentatives.available (List.finRange N) (pool sides)

noncomputable def additions {N : Nat} (sides : Bool → List (Fin N))
    (colour : EdgeColouring N) (blue : Fin 3) (i : Bool) :=
  multiple sides (exterior sides) colour blue (!i)

noncomputable def stage {N : Nat} (initial : Bool → List (Fin N))
    (colour : EdgeColouring N) (blue : Fin 3) : Nat → Bool → List (Fin N)
  | 0 => initial
  | t+1 => grown (stage initial colour blue t) (additions (stage initial colour blue t) colour blue)

theorem additions_exhaustive {N : Nat} (sides : Bool → List (Fin N))
    (colour : EdgeColouring N) (blue : Fin 3) (i : Bool) (x : Fin N) :
    x ∈ additions sides colour blue i ↔
      x ∉ pool sides ∧ TwoAttachments (fun x y => colour x y=blue) (sides (!i)) x := by
  rw [additions,mem_multiple]
  rw [exterior,DistinctRepresentatives.mem_available]
  simp only [List.mem_finRange,true_and]

theorem exterior_partition {N : Nat} (sides : Bool → List (Fin N)) (distinct : (pool sides).Nodup) :
    (pool sides++exterior sides).Perm (List.finRange N) := by
  have outside : ∀ x ∈ exterior sides,x ∉ pool sides :=
    fun x hx => ((DistinctRepresentatives.mem_available x (List.finRange N) (pool sides)).mp hx).2
  have exteriorDistinct : (exterior sides).Nodup := (List.nodup_finRange N).filter _
  apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨distinct,exteriorDistinct,?_⟩)
    (List.nodup_finRange N)).mpr
  · intro x
    simp only [List.mem_finRange,iff_true]
    by_cases inside : x ∈ pool sides
    · exact List.mem_append_left _ inside
    · exact List.mem_append_right _ ((DistinctRepresentatives.mem_available x (List.finRange N) (pool sides)).mpr
        ⟨List.mem_finRange x,inside⟩)
  · intro x hx y hy same
    exact outside y hy (same ▸ hx)

theorem clean_actual_layers {N m lower upper : Nat} (two : 2 ≤ m)
    (initial : Bool → List (Fin N))
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (initialPaths : ExactPaths (fun x y => colour x y=blue) initial lower upper)
    (initialDistinct : ∀ i,(initial i).Nodup)
    (initialApart : ∀ i,∀ x ∈ initial i,∀ y ∈ initial (!i),x ≠ y)
    (initialIndependent : ∀ i,∀ x ∈ initial i,∀ y ∈ initial i,x ≠ y → colour x y ≠ blue)
    (high : 2*m-1 ≤ upper) (cycleFree : ¬ MonochromaticCycle (2*m+1) colour)
    (layers : Nat) (room : lower+2*layers ≤ 2*m) :
    (∀ i,(stage initial colour blue layers i).Nodup) ∧
      (∀ i,∀ x ∈ stage initial colour blue layers i,∀ y ∈ stage initial colour blue layers (!i),x ≠ y) ∧
      (∀ i,∀ x ∈ stage initial colour blue layers i,∀ y ∈ stage initial colour blue layers i,
        x ≠ y → colour x y ≠ blue) ∧
      ExactPaths (fun x y => colour x y=blue) (stage initial colour blue layers) (lower+2*layers) upper := by
  apply BipartiteLayers.clean_layers two (stage initial colour blue)
    (fun t => additions (stage initial colour blue t) colour blue) colour symmetric blue initialPaths
    initialDistinct initialApart initialIndependent (fun _ _ => rfl) ?_ ?_ ?_ high cycleFree layers room
  · intro t i
    exact ((List.nodup_finRange N).filter _).filter _
  · intro t i x hx
    exact ((additions_exhaustive _ colour blue i x).mp hx).1
  · intro t i x hx
    exact ((additions_exhaustive _ colour blue i x).mp hx).2

theorem exact_growth {N : Nat} (initial : Bool → List (Fin N)) (colour : EdgeColouring N)
    (blue : Fin 3) (t : Nat) :
    (pool (stage initial colour blue (t+1))).length=
      (pool (stage initial colour blue t)).length+
      (multiple (stage initial colour blue t) (exterior (stage initial colour blue t)) colour blue false++
        multiple (stage initial colour blue t) (exterior (stage initial colour blue t)) colour blue true).length := by
  simp only [stage,pool,grown,additions,Bool.not_false,Bool.not_true,List.length_append]
  omega

#check additions_exhaustive
#print axioms additions_exhaustive
#check exterior_partition
#print axioms exterior_partition
#check clean_actual_layers
#print axioms clean_actual_layers
#check exact_growth
#print axioms exact_growth

end Erdos556External.ActualBipartiteLayers
