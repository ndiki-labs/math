module
import all Erdos556.ExternalRequirements
import all Erdos556.Statement

/-! Private #556, Christian Hissibini.
Semantic transport for the exact FLPS interface. A finite actual list
gives an injective labelled domain; symmetric Bool colours, simple cycles
and paths are transported with their actual vertices and exact lengths.
This proves no path-cycle Ramsey inequality and does not assume one.
-/
namespace Erdos556External.BoolDomainTransport

open Erdos556

def label {N : Nat} (vertices : List (Fin N)) (i : Fin vertices.length) : Fin N := vertices[i.val]

theorem label_injective {N : Nat} (vertices : List (Fin N)) (distinct : vertices.Nodup) :
    Function.Injective (label vertices) := by
  intro i j equal
  exact Fin.ext (distinct.eq_of_getElem_eq i.isLt j.isLt equal)

def matrix {N : Nat} (vertices : List (Fin N)) (colour : EdgeColouring N) (wanted : Fin 3)
    (i j : Fin vertices.length) : Bool := decide (colour (label vertices i) (label vertices j)=wanted)

theorem matrix_symmetric {N : Nat} (vertices : List (Fin N)) (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (wanted : Fin 3) :
    ∀ i j,matrix vertices colour wanted i j=matrix vertices colour wanted j i := by
  intro i j
  simp only [matrix,symmetric (label vertices i) (label vertices j)]

theorem lift_false_cycle {N n : Nat} (two : 2 ≤ n) (vertices : List (Fin N)) (distinct : vertices.Nodup)
    (colour : EdgeColouring N) (wanted other : Fin 3)
    (palette : ∀ x ∈ vertices,∀ y ∈ vertices,x ≠ y → colour x y=wanted ∨ colour x y=other)
    (cycle : Review.HasCycle (fun i j => matrix vertices colour wanted i j=false) n) :
    MonochromaticCycle n colour := by
  obtain ⟨order,orderDistinct,edges⟩ := cycle
  refine ⟨label vertices ∘ order,(label_injective vertices distinct).comp orderDistinct,other,?_⟩
  intro i
  have edge := edges i
  change decide (colour (label vertices (order i)) (label vertices (order (next i)))=wanted)=false at edge
  have notWanted : colour (label vertices (order i)) (label vertices (order (next i))) ≠ wanted :=
    of_decide_eq_false edge
  have different : label vertices (order i) ≠ label vertices (order (next i)) := by
    intro equal
    exact next_ne two i (orderDistinct (label_injective vertices distinct equal))
  exact (palette _ (List.getElem_mem _) _ (List.getElem_mem _) different).resolve_left notWanted

theorem lift_true_path {N u : Nat} (vertices : List (Fin N)) (distinct : vertices.Nodup)
    (colour : EdgeColouring N) (wanted : Fin 3)
    (path : OddWindows.Path (fun i j => matrix vertices colour wanted i j=true) u) :
    ∃ actual : OddWindows.Path (fun x y => colour x y=wanted) u,∀ i,actual.vertex i ∈ vertices := by
  let actual : OddWindows.Path (fun x y => colour x y=wanted) u := {
    vertex := label vertices ∘ path.vertex
    injective := (label_injective vertices distinct).comp path.injective
    step := fun i => of_decide_eq_true (path.step i) }
  exact ⟨actual,fun i => List.getElem_mem _⟩

#check label_injective
#print axioms label_injective
#check matrix_symmetric
#print axioms matrix_symmetric
#check lift_false_cycle
#print axioms lift_false_cycle
#check lift_true_path
#print axioms lift_true_path

end Erdos556External.BoolDomainTransport
