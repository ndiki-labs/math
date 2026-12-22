module
import all Erdos556External.CoupledLayerLengths798

/-! R66 PRESELECTED CANDIDATE, not kernel-admitted. Christian Hissibini.
The lower701 domain must be proved by the actual terms below; this file
changes no original798 source or historical receipt. Structural helpers
are not progress units. Selected consumer: ActualJFrame701.recruit. -/

/-! Private #556, Christian Hissibini.
r85 IMPAIRS-REDUCTION-COUCHES.md, "Duree du transport" and three
phase budgets, m>=701. Their sum actually leaves the stronger room
needed by LayerBlueAnchor.one_touched_anchor: lengths2m-4 and2m-3.
The actual stopping index being within those budgets REMAINS A PREMISE.
This proves real retained paths on the recruited stages, not just a
ceiling arithmetic check. Necessary new profile for the coupled J frame. Not an admitted root.
-/
namespace Erdos556External.CoupledLayerLengths701
open Erdos556 BipartiteLayerTransport ActualBipartiteLayers
set_option autoImplicit false

open CoupledLayerLengths798 (sourceSteps)

theorem stronger_room {m j : Nat} (tail : 701 ≤ m) (budget : j ≤ sourceSteps m) :
    6+2*j ≤ 2*m-4 := by
  unfold sourceSteps at budget
  omega

/-- The two actual path lengths required at the J-cleaning interface
survive all stages within the source's three-phase tail budget. -/
theorem retained_J_paths_after_tail_steps {N m j : Nat} (tail : 701 ≤ m)
    (initial : Bool → List (Fin N))
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (initialPaths : ExactPaths (fun x y => colour x y=blue) initial 6 (2*m-1))
    (initialDistinct : ∀ i,(initial i).Nodup)
    (initialApart : ∀ i,∀ x ∈ initial i,∀ y ∈ initial (!i),x ≠ y)
    (initialIndependent : ∀ i,∀ x ∈ initial i,∀ y ∈ initial i,x ≠ y → colour x y ≠ blue)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour)
    (stoppingIndexBudget : j ≤ sourceSteps m) :
    6+2*j ≤ 2*m-4 ∧ ExactPaths (fun x y => colour x y=blue)
      (stage initial colour blue j) (2*m-4) (2*m-3) := by
  have room := stronger_room tail stoppingIndexBudget
  obtain ⟨_,_,_,paths⟩ := clean_actual_layers (by omega) initial colour symmetric blue
    initialPaths initialDistinct initialApart initialIndependent (by omega) cycleFree j (by omega)
  refine ⟨room,?_⟩
  intro i k x hx y hy different length lower upper wantedParity
  exact paths i k x hx y hy different length (by omega) (by omega) wantedParity

#check retained_J_paths_after_tail_steps
#print axioms retained_J_paths_after_tail_steps

end Erdos556External.CoupledLayerLengths701
