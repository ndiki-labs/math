module
import all Erdos556External.MultipleLayerBudget

/-! Private #556, Christian Hissibini.
Source equation(4) on the actual recursively recruited layers. The q in
the bound is exactly the next increase in cut order, not an assumed
count. The exterior consists of all original vertices not yet admitted.
Initial prescribed paths and the side ceiling remain explicit. The
Furedi--Gunderson exterior bound and numeric stopping argument are OPEN.
-/
namespace Erdos556External.ActualLayerBudget

open Erdos556 BipartiteLayerTransport SaturatedExterior ActualBipartiteLayers

theorem actual_stage_budget {N m j : Nat} (two : 2 ≤ m)
    (initial : Bool → List (Fin N))
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (initialPaths : ExactPaths (fun x y => colour x y=blue) initial 6 (2*m-1))
    (initialDistinct : ∀ i,(initial i).Nodup)
    (initialApart : ∀ i,∀ x ∈ initial i,∀ y ∈ initial (!i),x ≠ y)
    (initialIndependent : ∀ i,∀ x ∈ initial i,∀ y ∈ initial i,x ≠ y → colour x y ≠ blue)
    (room : 6+2*j ≤ 2*m-1) (cycleFree : ¬ MonochromaticCycle (2*m+1) colour)
    (sideCap : Nat) (capPositive : 1 ≤ sideCap)
    (sideSizes : ∀ i,(stage initial colour blue j i).length ≤ sideCap) :
    (RamseyC9.colourGraph colour symmetric blue).edgeCount ≤
      (stage initial colour blue j false).length*(stage initial colour blue j true).length+
      (exterior (stage initial colour blue j)).length+
      (sideCap-1)*((pool (stage initial colour blue (j+1))).length-(pool (stage initial colour blue j)).length)+
      (RamseyC9.colourGraph colour symmetric blue).edgeCountIn (exterior (stage initial colour blue j)) := by
  obtain ⟨distinct,apart,independent,paths⟩ := clean_actual_layers two initial colour symmetric blue initialPaths
    initialDistinct initialApart initialIndependent (by omega) cycleFree j (by omega)
  have cutDistinct : (pool (stage initial colour blue j)).Nodup :=
    List.nodup_append.mpr ⟨distinct false,distinct true,apart false⟩
  have extDistinct : (exterior (stage initial colour blue j)).Nodup := (List.nodup_finRange N).filter _
  have outside : ∀ x ∈ exterior (stage initial colour blue j),x ∉ pool (stage initial colour blue j) :=
    fun x hx => ((DistinctRepresentatives.mem_available x (List.finRange N) _).mp hx).2
  have count := MultipleLayerBudget.global_layer_budget two (stage initial colour blue j)
    (exterior (stage initial colour blue j)) (exterior_partition _ cutDistinct) cutDistinct extDistinct apart outside
    colour symmetric blue independent paths room (by omega) cycleFree sideCap capPositive sideSizes
  have growth := exact_growth initial colour blue j
  have qExact : (multiple (stage initial colour blue j) (exterior (stage initial colour blue j)) colour blue false++
      multiple (stage initial colour blue j) (exterior (stage initial colour blue j)) colour blue true).length=
      (pool (stage initial colour blue (j+1))).length-(pool (stage initial colour blue j)).length := by omega
  rwa [qExact] at count

#check actual_stage_budget
#print axioms actual_stage_budget

end Erdos556External.ActualLayerBudget
