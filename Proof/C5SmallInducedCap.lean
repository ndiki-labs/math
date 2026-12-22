module
import Mathlib.Data.Finset.Basic
import all C5NeighbourhoodBudget
import all Erdos556External.ExteriorStrictQuarter

namespace Erdos556External.C5SmallInducedCap

open RamseyC12 C12RimSplice C12ShortCircumference
open scoped BigOperators
set_option autoImplicit false

private theorem complete_bound {n : Nat} (H : RamseyC9.Graph n) (xs : List (Fin n)) :
    H.edgeCountIn xs ≤ Nat.choose xs.length 2 := by
  induction xs with
  | nil => simp [RamseyC9.Graph.edgeCountIn]
  | cons x xs ih =>
    have degree : H.degreeIn xs x ≤ xs.length := List.countP_le_length
    change H.degreeIn xs x + H.edgeCountIn xs ≤ Nat.choose (xs.length + 1) 2
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    exact Nat.add_le_add degree ih

private theorem relation_through_eight {n : Nat} (H : RamseyC9.Graph n) (smallOrder : n ≤ 8)
    (avoid : ¬ ExteriorBlockReduction.ContainsExact H 5) :
    H.edgeCount ≤ ExteriorPotential.budget 3 (n - 1) := by
  have laws := ExteriorPotential.potential_laws 3 (by decide)
  refine ExteriorBlockReduction.edge_bound_from_two_connected H avoid _ laws.1 laws.2.1
    (fun a b ab _ => laws.2.2.1 a b ab) (fun a b h => laws.2.2.2 a b (by omega)) ?_
  intro p _ K connected noPentagon
  by_cases small : p < 5
  · have complete := complete_bound K (List.finRange p)
    rw [K.edgeCountIn_finRange, List.length_finRange] at complete
    have numeric : ∀ p : Fin 5, Nat.choose p.val 2 ≤ ExteriorPotential.budget 3 (p.val - 1) := by
      decide +kernel
    exact complete.trans (numeric ⟨p, small⟩)
  · exact ExteriorStrictQuarter.two_connected_exterior_cap (m := 2) (by decide) (by omega)
      K connected noPentagon

private theorem count_agrees {n : Nat} (G : Graph n) (xs : List (Fin n)) :
    (relation G).edgeCountIn xs = G.edgeCountIn xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (relation G).degreeIn xs x + (relation G).edgeCountIn xs =
      G.degreeIn xs x + G.edgeCountIn xs
    rw [ih]
    congr 1
    apply List.countP_congr
    intro y _
    cases edge : G.adj x y <;> simp [C12ShortCircumference.relation, edge]

theorem through_eight {n : Nat} (G : Graph n) (avoid : ¬ G.ContainsCycle 5)
    (S : Finset (Fin n)) (size : S.card ≤ 8) :
    G.edgeCountIn S.toList ≤ ExteriorPotential.budget 3 (S.card - 1) := by
  let xs := S.toList
  have length : xs.length = S.card := S.length_toList
  let label (i : Fin S.card) : Fin n := xs[i.val]'(by rw [length]; exact i.isLt)
  have injective : Function.Injective label := by
    intro a b eq
    exact Fin.ext (S.nodup_toList.getElem_inj_iff.mp eq)
  have mapped : (List.finRange S.card).map label = xs := by
    apply List.ext_getElem
    · simpa only [List.length_map, List.length_finRange] using length.symm
    · intro i hi hxs
      rw [List.getElem_map, List.getElem_finRange]
      rfl
  let H := relation G
  have local_avoid : ¬ ExteriorBlockReduction.ContainsExact (H.induced label) 5 :=
    fun cycle => avoid ((exact_iff G).mp
      (ExteriorBlockReduction.exact_cycle_of_induced H label injective cycle))
  have cap := relation_through_eight (H.induced label) size local_avoid
  rw [← (H.induced label).edgeCountIn_finRange, H.edgeCountIn_induced, mapped, count_agrees] at cap
  exact cap

theorem five {n : Nat} (G : Graph n) (avoid : ¬ G.ContainsCycle 5)
    (S : Finset (Fin n)) (size : S.card = 5) : G.edgeCountIn S.toList ≤ 7 := by
  have cap := through_eight G avoid S (by omega)
  rw [size] at cap
  exact cap

theorem eight {n : Nat} (G : Graph n) (avoid : ¬ G.ContainsCycle 5)
    (S : Finset (Fin n)) (size : S.card = 8) : G.edgeCountIn S.toList ≤ 16 := by
  have cap := through_eight G avoid S (by omega)
  rw [size] at cap
  exact cap

private theorem sum_delete_bound {n : Nat} (G : Graph n) (S : Finset (Fin n)) (cap : Nat)
    (bound : ∀ x ∈ S, G.edgeCountIn (S.erase x).toList ≤ cap) :
    S.card * G.edgeCountIn S.toList ≤ S.card * cap + 2 * G.edgeCountIn S.toList := by
  classical
  have deletes (x : Fin n) (hx : x ∈ S) :
      G.edgeCountIn S.toList ≤ cap + G.degreeIn S.toList x := by
    have disjoint : Disjoint ({x} : Finset (Fin n)) (S.erase x) := by
      rw [Finset.disjoint_singleton_left]
      exact Finset.notMem_erase x S
    have split := C5NeighbourhoodEdges.edge_split G {x} (S.erase x) disjoint
    rw [Finset.singleton_union, Finset.insert_erase hx, Finset.toList_singleton] at split
    have degree : G.degreeIn (S.erase x).toList x = G.degreeIn S.toList x := by
      rw [C5NeighbourhoodEdges.degree_card, C5NeighbourhoodEdges.degree_card, Finset.filter_erase,
        Finset.erase_eq_of_notMem (by simp [G.loopless])]
    have edge_zero : G.edgeCountIn [x] = 0 := rfl
    rw [edge_zero, Nat.zero_add] at split
    change G.edgeCountIn S.toList = G.edgeCountIn (S.erase x).toList +
      (G.degreeIn (S.erase x).toList x + 0) at split
    rw [Nat.add_zero, degree] at split
    rw [split]
    exact Nat.add_le_add_right (bound x hx) _
  have summed := Finset.sum_le_sum (fun x hx => deletes x hx)
  have degree_sum : (∑ x ∈ S, G.degreeIn S.toList x) = 2 * G.edgeCountIn S.toList := by
    rw [← S.toList_toFinset, List.sum_toFinset _ S.nodup_toList]
    simpa only [Finset.toList_toFinset] using G.degree_sum S.toList
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    degree_sum] at summed
  exact summed

theorem nine {n : Nat} (G : Graph n) (avoid : ¬ G.ContainsCycle 5)
    (S : Finset (Fin n)) (size : S.card = 9) : G.edgeCountIn S.toList ≤ 20 := by
  have summed := sum_delete_bound G S 16 (fun x hx =>
    eight G avoid (S.erase x) (by rw [Finset.card_erase_of_mem hx, size]))
  rw [size] at summed
  omega

theorem ten {n : Nat} (G : Graph n) (avoid : ¬ G.ContainsCycle 5)
    (S : Finset (Fin n)) (size : S.card = 10) : G.edgeCountIn S.toList ≤ 25 := by
  have summed := sum_delete_bound G S 20 (fun x hx =>
    nine G avoid (S.erase x) (by rw [Finset.card_erase_of_mem hx, size]))
  rw [size] at summed
  omega

end Erdos556External.C5SmallInducedCap

#print axioms Erdos556External.C5SmallInducedCap.five
#print axioms Erdos556External.C5SmallInducedCap.eight
#print axioms Erdos556External.C5SmallInducedCap.nine
#print axioms Erdos556External.C5SmallInducedCap.ten
