module
import all Erdos556External.CutEdgeBudget

/-! Private #556, Christian Hissibini.
r85 equation (4): actual partition of the exterior into simple and multiple
vertices. All degree caps follow from prescribed cut paths and real
attachments. The graph count covers the full labelled graph via an explicit
permutation, not a witness-induced restriction. No exterior extremal cap
or numerical saturation is proved here.
-/
namespace Erdos556External.ExteriorPartitionBudget

open Erdos556 BipartiteLayerTransport BipartiteLayerCleaning SaturatedExterior

noncomputable def multipleDomain {N : Nat} (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (colour : EdgeColouring N) (blue : Fin 3) : List (Fin N) := by
  classical
  exact exterior.filter (fun x => decide (x ∈ multiple sides exterior colour blue false++
    multiple sides exterior colour blue true))

theorem actual_partition {N : Nat} (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (colour : EdgeColouring N) (blue : Fin 3) :
    (simpleDomain sides exterior colour blue++multipleDomain sides exterior colour blue).Perm exterior := by
  classical
  let banned := multiple sides exterior colour blue false++multiple sides exterior colour blue true
  have same : exterior.filter (fun x => !decide (x ∈ banned))=simpleDomain sides exterior colour blue := by
    apply List.filter_congr
    intro x _
    simp [DistinctRepresentatives.available,simpleDomain,banned]
  have split := List.filter_append_perm (fun x => decide (x ∈ banned)) exterior
  rw [same] at split
  exact List.perm_append_comm.trans split

theorem multiple_subset {N : Nat} (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (colour : EdgeColouring N) (blue : Fin 3) : multipleDomain sides exterior colour blue ⊆ exterior := by
  classical
  exact List.filter_sublist.subset

theorem budget_from_actual_partition {N m lower upper : Nat} (two : 2 ≤ m)
    (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (partition : (pool sides++exterior).Perm (List.finRange N))
    (cutDistinct : (pool sides).Nodup) (extDistinct : exterior.Nodup)
    (apart : ∀ i,∀ a ∈ sides i,∀ b ∈ sides (!i),a ≠ b)
    (outside : ∀ x ∈ exterior,x ∉ pool sides)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (independent : ∀ i,∀ x ∈ sides i,∀ y ∈ sides i,x ≠ y → colour x y ≠ blue)
    (paths : ExactPaths (fun x y => colour x y=blue) sides lower upper)
    (low : lower ≤ 2*m-1) (high : 2*m-1 ≤ upper)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour)
    (sideCap : Nat) (sideSizes : ∀ i,(sides i).length ≤ sideCap) :
    (RamseyC9.colourGraph colour symmetric blue).edgeCount ≤
      (sides false).length*(sides true).length+
      (simpleDomain sides exterior colour blue).length+
      sideCap*(multipleDomain sides exterior colour blue).length+
      (RamseyC9.colourGraph colour symmetric blue).edgeCountIn
        (simpleDomain sides exterior colour blue++multipleDomain sides exterior colour blue) := by
  let G := RamseyC9.colourGraph colour symmetric blue
  let simples := simpleDomain sides exterior colour blue
  let multiples := multipleDomain sides exterior colour blue
  have listPart := actual_partition sides exterior colour blue
  have whole : (sides false++sides true++simples++multiples).Perm (List.finRange N) := by
    have changeExterior := listPart.append_left (pool sides)
    have shape : (sides false++sides true++simples++multiples).Perm (pool sides++(simples++multiples)) := by
      simp only [pool,List.append_assoc]
      exact List.Perm.refl _
    exact shape.trans (changeExterior.trans partition)
  obtain ⟨_,_,_,_,simple⟩ := simple_domain_data two sides exterior extDistinct apart outside colour symmetric
    blue paths low high cycleFree
  have simpleDegree : ∀ x ∈ simples,G.degreeIn (pool sides) x ≤ 1 := by
    intro x hx
    apply CutEdgeBudget.simple_degree_le_one G (pool sides) cutDistinct x
    intro a ha b hb edgeA edgeB
    exact simple x hx a ha b hb edgeA.2 edgeB.2
  have multipleDegree : ∀ x ∈ multiples,G.degreeIn (pool sides) x ≤ sideCap := by
    intro x hx
    have inExterior := multiple_subset sides exterior colour blue hx
    apply CutEdgeBudget.one_side_degree G (sides false) (sides true) sideCap (sideSizes false) (sideSizes true) x
    intro a ha b hb xa xb
    exact no_opposite_touches two sides apart colour symmetric blue paths low high cycleFree
      x (outside x inExterior) false a ha b hb xa.2 xb.2
  exact CutEdgeBudget.actual_global_budget G (sides false) (sides true) simples multiples sideCap whole
    (fun x hx y hy edge => independent false x hx y hy edge.1 edge.2)
    (fun x hx y hy edge => independent true x hx y hy edge.1 edge.2) simpleDegree multipleDegree

#check actual_partition
#print axioms actual_partition
#check multiple_subset
#print axioms multiple_subset
#check budget_from_actual_partition
#print axioms budget_from_actual_partition

end Erdos556External.ExteriorPartitionBudget
