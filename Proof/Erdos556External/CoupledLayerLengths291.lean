module
import all Erdos556External.ActualBipartiteLayers

/-! Private R67 candidate, Christian Hissibini.
Selected consumer ActualSaturatedStage291.recruit. Source r85 actual
layer transport and coupled291..700 contracts. This NEW sufficient phase
budget is a candidate until its real stopping index is recruited. The
lemma constructs retained real paths; it does not assume the stage exists
within this budget and does not prove Ramsey or recruit J.
-/
namespace Erdos556External.CoupledLayerLengths291
open Erdos556 BipartiteLayerTransport ActualBipartiteLayers
set_option autoImplicit false

def sourceSteps (m : Nat) : Nat :=
  (93*m+249)/250+(3*m+99)/100+(14*m+24)/25

theorem stronger_room {m j : Nat} (lower : 291≤m) (budget : j≤sourceSteps m) :
    6+2*j≤2*m-4 := by
  unfold sourceSteps at budget
  omega

theorem retained_J_paths_after_tail_steps {N m j : Nat} (lower : 291≤m)
    (initial : Bool → List (Fin N)) (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (initialPaths : ExactPaths (fun x y => colour x y=blue) initial 6 (2*m-1))
    (initialDistinct : ∀ i,(initial i).Nodup)
    (initialApart : ∀ i,∀ x∈initial i,∀ y∈initial (!i),x≠y)
    (initialIndependent : ∀ i,∀ x∈initial i,∀ y∈initial i,x≠y → colour x y≠blue)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour)
    (budget : j≤sourceSteps m) :
    6+2*j≤2*m-4 ∧ ExactPaths (fun x y => colour x y=blue)
      (stage initial colour blue j) (2*m-4) (2*m-3) := by
  have room := stronger_room lower budget
  obtain ⟨_,_,_,paths⟩ := clean_actual_layers (by omega) initial colour symmetric blue
    initialPaths initialDistinct initialApart initialIndependent (by omega) cycleFree j (by omega)
  refine ⟨room,?_⟩
  intro i k x hx y hy different length low high wantedParity
  exact paths i k x hx y hy different length (by omega) (by omega) wantedParity

#check retained_J_paths_after_tail_steps
#print axioms retained_J_paths_after_tail_steps
end Erdos556External.CoupledLayerLengths291
