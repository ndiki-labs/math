module
import all Erdos556External.QuarterDefectCleaning
import all Erdos556External.MaximalMatching

/-! Private #556, Christian Hissibini.
r85 one-large-block step. Under cycle-freeness, a maximum matching in
one colour has fewer than f edges: f edges would give the constructed
matching return. Its endpoints are removed. Inside the actual cleaned
side, the remainder is a clique of the other colour. The full anchor
class, not the side restriction, supplies the returning anchors.
-/
namespace Erdos556External.ClassCliqueCleaning

open Erdos556 Erdos556Splices CommonNeighbourPools DistinctRepresentatives MatchingStitch

theorem clean_class {N m a f : Nat} (positive : 1 ≤ f)
    (exactLength : 2*a+f=2*m+1) (connectors : f+1 ≤ a/2)
    (anchors side family : List (Fin N)) (anchorDistinct : anchors.Nodup)
    (familyDistinct : family.Nodup) (familySize : family.length=a)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (red green : Fin 3)
    (outside : ∀ w ∈ family,∀ x ∈ anchors,w ≠ x)
    (palette : ∀ x ∈ side,∀ y ∈ side,x ≠ y → colour x y=red ∨ colour x y=green)
    (degree : ∀ w ∈ family,anchors.length ≤ (neighbours anchors colour red w).length+6)
    (capacity : a+f+12 ≤ anchors.length)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour) :
    ∃ kept : List (Fin N),kept.Nodup ∧ kept ⊆ anchors ∧
      anchors.length ≤ kept.length+24+2*(f-1) ∧
      (∀ x ∈ kept,∀ y ∈ kept,a/2 ≤ (common family colour red x y).length) ∧
      ∀ x ∈ kept,∀ y ∈ kept,x ∈ side → y ∈ side → x ≠ y → colour x y=green := by
  classical
  obtain ⟨good,goodDistinct,goodSubset,goodBudget,codegrees⟩ :=
    QuarterDefectCleaning.clean_quarter anchors family anchorDistinct colour symmetric red degree
  let edge := fun x y => x ∈ side ∧ y ∈ side ∧ colour x y=red
  obtain ⟨pairs,valid,maximal⟩ := MaximalMatching.maximum edge good
  have few : pairs.length ≤ f-1 := by
    apply Nat.le_of_not_lt
    intro tooMany
    obtain ⟨truncated,truncatedSize⟩ := MaximalMatching.truncate edge good pairs valid f (by omega)
    apply cycleFree
    exact MatchingReturn.cycle_from_matching positive exactLength connectors anchors family (pairs.take f)
      anchorDistinct familyDistinct familySize truncatedSize truncated.1
      (List.Subset.trans truncated.2.1 goodSubset) colour symmetric red outside
      (fun p hp => (truncated.2.2 p hp).2.2)
      (fun x hx y hy => by
        have bound := codegrees x (truncated.2.1 hx) y (truncated.2.1 hy)
        simpa only [familySize] using bound) degree capacity
  let kept := available good (endpoints pairs)
  have keptMember : ∀ x,x ∈ kept ↔ x ∈ good ∧ x ∉ endpoints pairs := fun x => mem_available x _ _
  have keptSubset : kept ⊆ good := fun _ hx => ((keptMember _).mp hx).1
  have budget := available_budget good (endpoints pairs) goodDistinct
  have size := endpoints_length pairs
  change good.length ≤ kept.length+(endpoints pairs).length at budget
  have noEdges := MaximalMatching.remainder_no_edges edge good pairs valid maximal
  refine ⟨kept,goodDistinct.filter _,List.Subset.trans keptSubset goodSubset,by omega,?_,?_⟩
  · intro x hx y hy
    have bound := codegrees x (keptSubset hx) y (keptSubset hy)
    simpa only [familySize] using bound
  · intro x hx y hy xs ys different
    apply (palette x xs y ys different).resolve_left
    intro redEdge
    exact noEdges x hx y hy different ⟨xs,ys,redEdge⟩

#check clean_class
#print axioms clean_class

end Erdos556External.ClassCliqueCleaning
