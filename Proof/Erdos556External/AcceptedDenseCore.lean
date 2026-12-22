module
import all RamseyC9.DegreePeeling
import all Erdos556.DenseCorePaths
import all Erdos556.Statement

/-! Private #556, Christian Hissibini.
Reuse the generic degree-peeling theorem from the pinned, fully replayed
accepted C9 proof, without altering that source. A strict excess over its
EXACT deletion budget produces an actual nonempty high-degree subgraph.
The final labelling is injective into the original listed vertices and
uses the actual blue edges, including explicit exclusion of the diagonal.
The global edge surplus and source numerical profile remain caller inputs.
-/
namespace Erdos556External.AcceptedDenseCore

open Erdos556

def label {N : Nat} (vertices : List (Fin N)) (i : Fin vertices.length) : Fin N := vertices[i.val]

theorem label_injective {N : Nat} (vertices : List (Fin N)) (distinct : vertices.Nodup) :
    Function.Injective (label vertices) := by
  intro i j equal
  exact Fin.ext (distinct.eq_of_getElem_eq i.isLt j.isLt equal)

theorem indexed_degree {N : Nat} (G : RamseyC9.Graph N) (vertices : List (Fin N))
    (i : Fin vertices.length) :
    (DenseCorePaths.neighbours (fun a b => G.Adj (label vertices a) (label vertices b)) i).length=
      G.degreeIn vertices (label vertices i) := by
  classical
  have mapped : (List.finRange vertices.length).map (label vertices)=vertices := by
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      simp [label]
  have transport := G.degreeIn_induced (label vertices) (List.finRange vertices.length) i
  rw [mapped] at transport
  rw [← transport]
  simp only [DenseCorePaths.neighbours,RamseyC9.Graph.degreeIn,List.countP_eq_length_filter]
  rfl

theorem core_from_edge_surplus {N : Nat} (G : RamseyC9.Graph N) (cutoff : Nat)
    (host : List (Fin N)) (distinct : host.Nodup)
    (surplus : RamseyC9.deletionBudget cutoff host.length < G.edgeCountIn host) :
    ∃ vertices : List (Fin N),vertices.Nodup ∧ vertices ⊆ host ∧ cutoff+2 ≤ vertices.length ∧
      ∀ x ∈ vertices,cutoff < G.degreeIn vertices x := by
  obtain ⟨core⟩ := G.exists_degreeCore cutoff host distinct
  have nonempty : core.vertices ≠ [] := by
    intro empty
    have bound := core.refined_budget
    simp only [empty,RamseyC9.Graph.edgeCountIn,RamseyC9.deletionBudget,Nat.add_zero,Nat.zero_add] at bound
    omega
  have positive := List.length_pos_iff.mpr nonempty
  let first := core.vertices[0]'(by omega)
  have firstIn : first ∈ core.vertices := List.getElem_mem _
  have degree := core.min_degree first firstIn
  have atMost := G.degreeIn_le_pred_length firstIn
  exact ⟨core.vertices,core.nodup,core.subset,by omega,core.min_degree⟩

theorem actual_indexed_core {N : Nat} (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3) (cutoff : Nat)
    (host : List (Fin N)) (distinct : host.Nodup)
    (surplus : RamseyC9.deletionBudget cutoff host.length <
      (RamseyC9.colourGraph colour symmetric blue).edgeCountIn host)
    (dense : host.length+2 < 2*(cutoff+1)) :
    ∃ (s : Nat) (labels : Fin s → Fin N),Function.Injective labels ∧
      (∀ i,labels i ∈ host) ∧ cutoff+2 ≤ s ∧ s ≤ host.length ∧ s+2 < 2*(cutoff+1) ∧
      ∀ i,cutoff+1 ≤ (DenseCorePaths.neighbours
        (fun a b => a ≠ b ∧ colour (labels a) (labels b)=blue) i).length := by
  let G := RamseyC9.colourGraph colour symmetric blue
  obtain ⟨vertices,nodup,subset,many,degree⟩ := core_from_edge_surplus G cutoff host distinct surplus
  have inj := label_injective vertices nodup
  have lengthBound := nodup.length_le_of_subset subset
  refine ⟨vertices.length,label vertices,inj,fun i => subset (List.getElem_mem i.isLt),
    many,lengthBound,by omega,?_⟩
  intro i
  have equivalent : (fun a b : Fin vertices.length => a ≠ b ∧ colour (label vertices a) (label vertices b)=blue)=
      (fun a b => G.Adj (label vertices a) (label vertices b)) := by
    funext a b
    apply propext
    constructor
    · intro facts
      exact ⟨fun equal => facts.1 (inj equal),facts.2⟩
    · intro facts
      exact ⟨fun same => facts.1 (congrArg (label vertices) same),facts.2⟩
  rw [equivalent,indexed_degree]
  have bound := degree (label vertices i) (List.getElem_mem i.isLt)
  omega

#check label_injective
#print axioms label_injective
#check indexed_degree
#print axioms indexed_degree
#check core_from_edge_surplus
#print axioms core_from_edge_surplus
#check actual_indexed_core
#print axioms actual_indexed_core

end Erdos556External.AcceptedDenseCore
