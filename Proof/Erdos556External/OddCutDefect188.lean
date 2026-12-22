module
import all Erdos556External.OddCutOverlap188
import all Erdos556External.ExteriorPartitionBudget
import Mathlib.Data.List.Nodup

/-! Christian Hissibini, private. Keep the exact missing cross-edge count
when bounding the total number of edges of one colour. The list partition
and the degree caps refer to the original complete graph. -/
namespace Erdos556External.OddCutDefect188

open Erdos556 OddCutGeometry188
open BipartiteLayerTransport BipartiteLayerCleaning SaturatedExterior ExteriorPartitionBudget
set_option autoImplicit false

def fromLists {N : Nat} (left right : List (Fin N))
    (distinct : (left ++ right).Nodup) : Cut N where
  left := left.toFinset
  right := right.toFinset
  apart := Finset.disjoint_left.mpr (fun a inL inR =>
    (List.nodup_append.mp distinct).2.2 a (List.mem_toFinset.mp inL)
      a (List.mem_toFinset.mp inR) rfl)

theorem fromLists_outside {N : Nat} (left right outside : List (Fin N))
    (distinct : (left ++ right).Nodup) (partition : (left ++ right ++ outside).Perm (List.finRange N)) :
    (fromLists left right distinct).outside = outside.toFinset := by
  classical
  have nodup := partition.nodup_iff.mpr (List.nodup_finRange _)
  have separate := (List.nodup_append.mp nodup).2.2
  ext a
  simp only [Cut.outside, Cut.inside, fromLists, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_union, List.mem_toFinset, ← List.mem_append]
  constructor
  · intro misses
    have present := partition.mem_iff.mpr (List.mem_finRange a)
    exact (List.mem_append.mp present).resolve_left misses
  · intro present inSides
    exact separate a inSides a present rfl

private theorem crossing_cards {N : Nat} (left right : List (Fin N)) (distinct : (left ++ right).Nodup)
    (colour : EdgeColouring N) (symmetric : ∀ x y, colour x y = colour y x) (c : Fin 3) :
    ((left.map ((RamseyC9.colourGraph colour symmetric c).degreeIn right)).sum) +
      ((fromLists left right distinct).missing colour c).card = left.length * right.length := by
  classical
  let pairs : List (Fin N × Fin N) := left ×ˢ right
  have nodup := List.nodup_append.mp distinct
  have pairsDistinct : pairs.Nodup := nodup.1.product nodup.2.1
  have product : pairs.toFinset = left.toFinset ×ˢ right.toFinset := by
    ext edge
    rcases edge with ⟨a, b⟩
    simp [pairs]
  let present := fun edge : Fin N × Fin N => colour edge.1 edge.2 = c
  have split := Finset.card_filter_add_card_filter_not (s := pairs.toFinset) present
  have actual : (pairs.toFinset.filter present).card =
      (left.map ((RamseyC9.colourGraph colour symmetric c).degreeIn right)).sum := by
    rw [pairsDistinct.card_eq_countP (P := present)]
    change (left.flatMap (fun a => right.map (fun b => (a, b)))).countP (fun p => decide (present p)) = _
    rw [List.countP_flatMap]
    congr 1
    apply List.map_congr_left
    intro a inL
    rw [Function.comp_apply, List.countP_map, RamseyC9.Graph.degreeIn]
    apply List.countP_congr
    intro b inR
    have different := nodup.2.2 a inL b inR
    simp [present, RamseyC9.colourGraph, different]
  have card := List.toFinset_card_of_nodup pairsDistinct
  change pairs.toFinset.card = (left ×ˢ right).length at card
  rw [List.length_product,product] at card
  rw [actual, product] at split
  have missing : (fromLists left right distinct).missing colour c =
      (left.toFinset ×ˢ right.toFinset).filter (fun edge => ¬ present edge) := rfl
  rw [missing]
  omega

theorem count_from_partition {N : Nat} (left right simple multiple : List (Fin N))
    (distinct : (left ++ right).Nodup)
    (colour : EdgeColouring N) (symmetric : ∀ x y, colour x y = colour y x) (c : Fin 3)
    (partition : (left ++ right ++ (simple ++ multiple)).Perm (List.finRange N))
    (leftIndependent : ∀ a ∈ left, ∀ b ∈ left, a ≠ b → colour a b ≠ c)
    (rightIndependent : ∀ a ∈ right, ∀ b ∈ right, a ≠ b → colour a b ≠ c)
    (cap : Nat)
    (simpleDegree : ∀ a ∈ simple, (RamseyC9.colourGraph colour symmetric c).degreeIn (left ++ right) a ≤ 1)
    (multipleDegree : ∀ a ∈ multiple,
      (RamseyC9.colourGraph colour symmetric c).degreeIn (left ++ right) a ≤ cap) :
    ((fromLists left right distinct).missing colour c).card +
      (RamseyC9.colourGraph colour symmetric c).edgeCount ≤
      left.length * right.length + simple.length + cap*multiple.length +
        (RamseyC9.colourGraph colour symmetric c).edgeCountIn (simple ++ multiple) := by
  classical
  let G := RamseyC9.colourGraph colour symmetric c
  have rows := CutEdgeBudget.row_sum_le simple (G.degreeIn (left ++ right)) 1 simpleDegree
  have multis := CutEdgeBudget.row_sum_le multiple (G.degreeIn (left ++ right)) cap multipleDegree
  have outside := G.edgeCountIn_append (left ++ right) (simple ++ multiple)
  rw [CutEdgeBudget.cross_symmetric G (left ++ right) (simple ++ multiple),
    List.map_append, List.sum_append] at outside
  have total := G.edgeCountIn_perm partition
  rw [G.edgeCountIn_finRange] at total
  rw [total, G.edgeCountIn_append left right,
    CutEdgeBudget.independent_edges_zero G left
      (fun a ha b hb edge => leftIndependent a ha b hb edge.1 edge.2),
    CutEdgeBudget.independent_edges_zero G right
      (fun a ha b hb edge => rightIndependent a ha b hb edge.1 edge.2)] at outside
  have cross := crossing_cards left right distinct colour symmetric c
  change (left.map (G.degreeIn right)).sum+((fromLists left right distinct).missing colour c).card=
    left.length*right.length at cross
  rw [Nat.mul_comm multiple.length cap] at multis
  simp only [Nat.mul_one] at rows
  change ((fromLists left right distinct).missing colour c).card + G.edgeCount ≤
    left.length*right.length+simple.length+cap*multiple.length+G.edgeCountIn (simple++multiple)
  omega

#print axioms fromLists_outside
#print axioms count_from_partition

end Erdos556External.OddCutDefect188
