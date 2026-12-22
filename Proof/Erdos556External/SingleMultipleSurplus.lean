module
import all Erdos556External.ExteriorPartitionBudget
import all Erdos556External.PeelingBudgetIdentity

/-! Private #556, Christian Hissibini.
r85 coupled-order budget, including the distinct branches with ONE or NO
multiple exterior vertex. Derive the real simple-domain edge surplus from
the global edge count; no degeneracy/edge surplus of that domain is assumed.
The source strict global numerical inequality and saturation q<=1 remain
explicit. Exterior paths, decomposition and all degree caps are actual.
-/
namespace Erdos556External.SingleMultipleSurplus

open Erdos556 BipartiteLayerTransport SaturatedExterior ExteriorPartitionBudget

theorem one_vertex_edges_zero {N : Nat} (G : RamseyC9.Graph N) (vertices : List (Fin N))
    (few : vertices.length ≤ 1) : G.edgeCountIn vertices=0 := by
  cases vertices with
  | nil => rfl
  | cons x rest =>
    have empty : rest=[] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at few; omega)
    subst rest
    rfl

theorem exterior_edge_budget {N : Nat} (G : RamseyC9.Graph N) (simples multiples : List (Fin N))
    (few : multiples.length ≤ 1) :
    G.edgeCountIn (simples++multiples) ≤ G.edgeCountIn simples+simples.length*multiples.length := by
  have cross := CutEdgeBudget.row_sum_le simples (G.degreeIn multiples) multiples.length
    (fun _ _ => List.countP_le_length)
  rw [G.edgeCountIn_append,one_vertex_edges_zero G multiples few]
  omega

theorem surplus_from_global_budget {N m lower upper : Nat} (two : 2 ≤ m)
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
    (sideCap cutoff : Nat) (sideSizes : ∀ i,(sides i).length ≤ sideCap)
    (few : (multipleDomain sides exterior colour blue).length ≤ 1)
    (positive : 1 ≤ exterior.length)
    (slack : cutoff+2 ≤ exterior.length+sideCap)
    (strict : (sides false).length*(sides true).length+2*exterior.length+sideCap-2+
      RamseyC9.deletionBudget cutoff (exterior.length-1) < (RamseyC9.colourGraph colour symmetric blue).edgeCount) :
    RamseyC9.deletionBudget cutoff (simpleDomain sides exterior colour blue).length <
      (RamseyC9.colourGraph colour symmetric blue).edgeCountIn (simpleDomain sides exterior colour blue) := by
  let G := RamseyC9.colourGraph colour symmetric blue
  let simples := simpleDomain sides exterior colour blue
  let multiples := multipleDomain sides exterior colour blue
  have part := (actual_partition sides exterior colour blue).length_eq
  change (simples++multiples).length=exterior.length at part
  rw [List.length_append] at part
  have count := budget_from_actual_partition two sides exterior partition cutDistinct extDistinct apart outside
    colour symmetric blue independent paths low high cycleFree sideCap sideSizes
  change G.edgeCount ≤ (sides false).length*(sides true).length+simples.length+sideCap*multiples.length+
    G.edgeCountIn (simples++multiples) at count
  have external := exterior_edge_budget G simples multiples few
  apply Nat.lt_of_not_ge
  intro noSurplus
  change G.edgeCountIn simples ≤ RamseyC9.deletionBudget cutoff simples.length at noSurplus
  change multiples.length ≤ 1 at few
  by_cases empty : multiples.length=0
  · have allSimple : simples.length=exterior.length := by omega
    have recurrence : RamseyC9.deletionBudget cutoff exterior.length=
        RamseyC9.deletionBudget cutoff (exterior.length-1)+min cutoff (exterior.length-1) := by
      have size : exterior.length=(exterior.length-1)+1 := by omega
      exact congrArg (RamseyC9.deletionBudget cutoff) size
    rw [allSimple,recurrence] at noSurplus
    have drop : min cutoff (exterior.length-1) ≤ cutoff := Nat.min_le_left _ _
    rw [empty,Nat.mul_zero,Nat.add_zero] at count external
    change (sides false).length*(sides true).length+2*exterior.length+sideCap-2+
      RamseyC9.deletionBudget cutoff (exterior.length-1) < G.edgeCount at strict
    omega
  · have one : multiples.length=1 := by omega
    have missing : simples.length=exterior.length-1 := by omega
    rw [one,Nat.mul_one] at count external
    rw [missing] at noSurplus count external
    change (sides false).length*(sides true).length+2*exterior.length+sideCap-2+
      RamseyC9.deletionBudget cutoff (exterior.length-1) < G.edgeCount at strict
    omega

#check one_vertex_edges_zero
#print axioms one_vertex_edges_zero
#check exterior_edge_budget
#print axioms exterior_edge_budget
#check surplus_from_global_budget
#print axioms surplus_from_global_budget

end Erdos556External.SingleMultipleSurplus
