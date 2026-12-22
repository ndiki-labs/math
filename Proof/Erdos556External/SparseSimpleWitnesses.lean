module
import all Erdos556External.ActualTailJFromSparse

/-! Private #556, Christian Hissibini. Actual canonical simple witnesses
at the SAME sparse stopping stage. Stock and unique-blue-anchor property
derived from complete exterior, real growth and preserved paths.
Support for the nucleus return; not a separately admitted progress unit.
-/
namespace Erdos556External.SparseSimpleWitnesses
open Erdos556 BipartiteLayerTransport ActualBipartiteLayers SaturatedExterior
set_option autoImplicit false

noncomputable def reserve {N : Nat} (initial : Bool → List (Fin N))
    (colour : EdgeColouring N) (blue : Fin 3) (j : Nat) : List (Fin N) :=
  simpleDomain (stage initial colour blue j) (exterior (stage initial colour blue j)) colour blue

theorem at_actual_stop {m j : Nat} (tail : 1499≤m)
    (initial : Bool → List (Fin (8*m+1)))
    (colour : EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (initialPaths : ExactPaths (fun x y => colour x y=blue) initial 6 (2*m-1))
    (initialDistinct : ∀ i,(initial i).Nodup)
    (initialApart : ∀ i,∀ x∈initial i,∀ y∈initial (!i),x≠y)
    (initialIndependent : ∀ i,∀ x∈initial i,∀ y∈initial i,x≠y → colour x y≠blue)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour)
    (budget : j≤TailLayerLengths.sourceSteps m)
    (cutCap : (pool (stage initial colour blue j)).length<7*m-4)
    (sparse : (pool (stage initial colour blue (j+1))).length-
      (pool (stage initial colour blue j)).length≤1) :
    (reserve initial colour blue j).Nodup ∧ m+5≤(reserve initial colour blue j).length ∧
      reserve initial colour blue j ⊆ exterior (stage initial colour blue j) ∧
      (∀ x∈reserve initial colour blue j,x∉pool (stage initial colour blue j)) ∧
      ∀ x∈reserve initial colour blue j,∀ a∈pool (stage initial colour blue j),
        ∀ b∈pool (stage initial colour blue j),colour x a=blue → colour x b=blue → a=b := by
  have room : 6+2*j≤2*m-4 := by unfold TailLayerLengths.sourceSteps at budget;omega
  obtain ⟨distinct,apart,_,paths⟩ := clean_actual_layers (by omega) initial colour symmetric blue
    initialPaths initialDistinct initialApart initialIndependent (by omega) cycleFree j (by omega)
  let sides := stage initial colour blue j
  let ext := exterior sides
  let removed := multiple sides ext colour blue false++multiple sides ext colour blue true
  have cutDistinct : (pool sides).Nodup := List.nodup_append.mpr ⟨distinct false,distinct true,apart false⟩
  have extDistinct : ext.Nodup := (List.nodup_finRange _).filter _
  have outside : ∀ x∈ext,x∉pool sides :=
    fun x hx => ((DistinctRepresentatives.mem_available x (List.finRange _) _).mp hx).2
  have info := simple_domain_data (by omega) sides ext extDistinct apart outside colour symmetric blue
    paths (by omega) (Nat.le_refl _) cycleFree
  have total := (exterior_partition sides cutDistinct).length_eq
  change (pool sides++ext).length=(List.finRange (8*m+1)).length at total
  simp only [List.length_append,List.length_finRange] at total
  have growth := exact_growth initial colour blue j
  change (pool (stage initial colour blue (j+1))).length=(pool sides).length+removed.length at growth
  change (pool (stage initial colour blue (j+1))).length-(pool sides).length≤1 at sparse
  have few : removed.length≤1 := by omega
  change (pool sides).length<7*m-4 at cutCap
  have counted := info.2.2.1
  change ext.length≤(simpleDomain sides ext colour blue).length+removed.length at counted
  have stock : m+5≤(simpleDomain sides ext colour blue).length := by omega
  exact ⟨info.1,stock,info.2.1,info.2.2.2.1,info.2.2.2.2⟩

#check at_actual_stop
end Erdos556External.SparseSimpleWitnesses
