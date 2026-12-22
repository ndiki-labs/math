module
import all Erdos556External.DominantColourDensity
import all Erdos556External.PeelingBudgetIdentity

/-! Private Erdős #556 handoff for Christian Hissibini. On the actual
colour graph, charge the degree peeling at its exact cost. A contradiction
for the retained dense cores of C₈ and C₁₀ suffices for the two master cases. -/
namespace Erdos556External.TeamSmallEvenDenseCore

open Erdos556 RamseyC9 PeelingBudgetIdentity
set_option autoImplicit false

private theorem recruit_colour {N threshold : Nat}
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀ x y, colour x y = colour y x)
    (enough : 6 * threshold ≤ N * (N - 1) + 4) :
    ∃ c : Fin 3, threshold ≤ (colourGraph colour symmetric c).edgeCount := by
  let G := colourGraph colour symmetric
  have total := DominantColourDensity.actual_edge_partition colour symmetric
  change 2 * ((G 0).edgeCount + (G 1).edgeCount + (G 2).edgeCount) = N * (N - 1) at total
  by_cases red : threshold ≤ (G 0).edgeCount
  · exact ⟨0, red⟩
  by_cases blue : threshold ≤ (G 1).edgeCount
  · exact ⟨1, blue⟩
  exact ⟨2, by change threshold ≤ (G 2).edgeCount; omega⟩

private theorem recruit_core {N : Nat} (G : Graph N) (cutoff : Nat)
    (surplus : deletionBudget cutoff N < G.edgeCount) :
    ∃ vertices : List (Fin N), vertices.Nodup ∧
      cutoff + 2 ≤ vertices.length ∧ vertices.length ≤ N ∧
      (∀ v ∈ vertices, cutoff + 1 ≤ G.degreeIn vertices v) ∧
      G.edgeCount + deletionBudget cutoff vertices.length ≤
        G.edgeCountIn vertices + deletionBudget cutoff N := by
  obtain ⟨core⟩ := G.exists_degreeCore cutoff (List.finRange N) (List.nodup_finRange N)
  have paid := core.refined_budget
  rw [G.edgeCountIn_finRange, List.length_finRange] at paid
  have nonempty : core.vertices ≠ [] := by
    intro empty
    simp [empty, deletionBudget, Graph.edgeCountIn] at paid
    omega
  have positive := List.length_pos_iff.mpr nonempty
  let v := core.vertices[0]'positive
  have member : v ∈ core.vertices := List.getElem_mem _
  have degree := core.min_degree v member
  have maxDegree := G.degreeIn_le_pred_length member
  have upper := core.nodup.length_le_of_subset core.subset
  rw [List.length_finRange] at upper
  exact ⟨core.vertices, core.nodup, by omega, upper,
    fun x hx => Nat.succ_le_of_lt (core.min_degree x hx), paid⟩

private theorem edgeCountIn_le_triangle {N : Nat} (G : Graph N) (vertices : List (Fin N)) :
    G.edgeCountIn vertices ≤ triangle vertices.length := by
  induction vertices with
  | nil => exact Nat.le_refl _
  | cons v tail ih =>
    have row : G.degreeIn tail v ≤ tail.length := List.countP_le_length
    change G.degreeIn tail v + G.edgeCountIn tail ≤ triangle (tail.length + 1)
    rw [triangle]
    omega

private theorem short_eight :
    ∀ s : Fin 9, 7 ≤ s.val → triangle s.val + 9 < 5 * s.val := by decide

private theorem short_ten :
    ∀ s : Fin 13, 8 ≤ s.val → triangle s.val < 6 * s.val := by decide

/-- Select a real induced core of a colour on K₂₉. It costs at most five
edges per discarded vertex, with the sharp deletion budget used in Lean. -/
theorem c8_core (colour : Erdos556.EdgeColouring 29) (symmetric : ∀ x y, colour x y = colour y x) :
    ∃ (c : Fin 3) (vertices : List (Fin 29)), vertices.Nodup ∧ 9 ≤ vertices.length ∧
      vertices.length ≤ 29 ∧
      (∀ v ∈ vertices, 6 ≤ (colourGraph colour symmetric c).degreeIn vertices v) ∧
      5 * vertices.length ≤ (colourGraph colour symmetric c).edgeCountIn vertices + 9 := by
  obtain ⟨c, dense⟩ := recruit_colour (threshold := 136) colour symmetric (by decide)
  let G := colourGraph colour symmetric c
  have start : deletionBudget 5 29 = 130 := by decide
  obtain ⟨vertices, distinct, lower, upper, minimum, paid⟩ :=
    recruit_core G 5 (by rw [start]; exact Nat.lt_of_lt_of_le (by decide : 130 < 136) dense)
  rw [start, budget_formula 5 vertices.length (by omega)] at paid
  change 136 ≤ G.edgeCount at dense
  have retained : 5 * vertices.length ≤ G.edgeCountIn vertices + 9 := by omega
  have length : 9 ≤ vertices.length := by
    apply Nat.le_of_not_lt
    intro tooSmall
    have cap := edgeCountIn_le_triangle G vertices
    have bad := short_eight ⟨vertices.length, tooSmall⟩ lower
    change triangle vertices.length + 9 < 5 * vertices.length at bad
    omega
  exact ⟨c, vertices, distinct, length, upper, minimum, retained⟩

/-- Select a real induced core of a colour on K₃₇. It has at least six
edges per retained vertex and minimum degree at least seven. -/
theorem c10_core (colour : Erdos556.EdgeColouring 37) (symmetric : ∀ x y, colour x y = colour y x) :
    ∃ (c : Fin 3) (vertices : List (Fin 37)), vertices.Nodup ∧ 13 ≤ vertices.length ∧
      vertices.length ≤ 37 ∧
      (∀ v ∈ vertices, 7 ≤ (colourGraph colour symmetric c).degreeIn vertices v) ∧
      6 * vertices.length ≤ (colourGraph colour symmetric c).edgeCountIn vertices := by
  obtain ⟨c, dense⟩ := recruit_colour (threshold := 222) colour symmetric (by decide)
  let G := colourGraph colour symmetric c
  have start : deletionBudget 6 37 = 201 := by decide
  obtain ⟨vertices, distinct, lower, upper, minimum, paid⟩ :=
    recruit_core G 6 (by rw [start]; exact Nat.lt_of_lt_of_le (by decide : 201 < 222) dense)
  rw [start, budget_formula 6 vertices.length (by omega)] at paid
  change 222 ≤ G.edgeCount at dense
  have retained : 6 * vertices.length ≤ G.edgeCountIn vertices := by omega
  have length : 13 ≤ vertices.length := by
    apply Nat.le_of_not_lt
    intro tooSmall
    have cap := edgeCountIn_le_triangle G vertices
    have bad := short_ten ⟨vertices.length, tooSmall⟩ lower
    change triangle vertices.length < 6 * vertices.length at bad
    omega
  exact ⟨c, vertices, distinct, length, upper, minimum, retained⟩

#check c8_core
#check c10_core
#print axioms c8_core
#print axioms c10_core
end Erdos556External.TeamSmallEvenDenseCore
