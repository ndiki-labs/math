module
import all Erdos556External.SelectedDegreeBudget

/-! Private Erdős #556 collaboration under Christian Hissibini.
Two fresh neighbor sets either intersect in one bridge vertex or
have an edge across them supplying two bridge vertices. -/
namespace Erdos556External.EvenDeficitBridge

open RamseyC9 Finset
open scoped Classical BigOperators
set_option autoImplicit false

private theorem cross_missing {n : Nat} (G : Graph n) {L R A : Finset (Fin n)}
    (separate : Disjoint L R) (left : L ⊆ A) (right : R ⊆ A)
    (absent : ∀ x∈L,∀ y∈R,¬G.Adj x y) :
    L.card*R.card ≤ (EdgeDeficitBudget.missing G).edgeCountIn A.toList := by
  classical
  let D := EdgeDeficitBudget.missing G
  let cover := A.toList.filter (fun x => decide (x∈L∪R))
  have nodup : (L.toList++R.toList).Nodup := by
    refine List.nodup_append.mpr ⟨L.nodup_toList,R.nodup_toList,?_⟩
    intro x hx y hy eq
    exact disjoint_left.mp separate (mem_toList.mp hx) (eq.symm ▸ mem_toList.mp hy)
  have permutation : (L.toList++R.toList).Perm cover := by
    apply (List.perm_ext_iff_of_nodup nodup (A.nodup_toList.filter _)).mpr
    intro x
    constructor
    · intro h
      rcases List.mem_append.mp h with h | h
      · have inside := mem_toList.mp h
        exact List.mem_filter.mpr ⟨mem_toList.mpr (left inside),decide_eq_true (mem_union_left _ inside)⟩
      · have inside := mem_toList.mp h
        exact List.mem_filter.mpr ⟨mem_toList.mpr (right inside),decide_eq_true (mem_union_right _ inside)⟩
    · intro h
      rcases mem_union.mp (of_decide_eq_true (List.mem_filter.mp h).2) with h | h
      · exact List.mem_append_left _ (mem_toList.mpr h)
      · exact List.mem_append_right _ (mem_toList.mpr h)
  have contains : D.edgeCountIn (L.toList++R.toList) ≤ D.edgeCountIn A.toList := by
    rw [D.edgeCountIn_perm permutation]
    exact EdgeDeficitBudget.sublist_edges D List.filter_sublist
  have rows (x : Fin n) (hx : x∈L) : D.degreeIn R.toList x=R.card := by
    unfold Graph.degreeIn
    rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup (R.nodup_toList.filter _),
      List.toFinset_filter,toList_toFinset]
    congr 1
    ext y
    simp only [mem_filter,decide_eq_true_eq,and_iff_left_iff_imp]
    intro hy
    change x≠y ∧ ¬G.Adj x y
    exact ⟨fun eq=>disjoint_left.mp separate hx (eq.symm ▸ hy),absent x hx y hy⟩
  have sums : (L.toList.map (D.degreeIn R.toList)).sum=L.card*R.card := by
    rw [←List.sum_toFinset _ L.nodup_toList,toList_toFinset]
    exact Finset.sum_const_nat rows
  change L.card*R.card ≤ D.edgeCountIn A.toList
  rw [←sums,D.edgeCountIn_append] at *
  omega

theorem join {n : Nat} (G : Graph n) {L R A : Finset (Fin n)}
    (left : L ⊆ A) (right : R ⊆ A)
    (budget : (EdgeDeficitBudget.missing G).edgeCountIn A.toList < L.card*R.card) :
    (∃ z∈L, z∈R) ∨ (∃ x∈L,∃ y∈R,G.Adj x y) := by
  classical
  by_cases separate : Disjoint L R
  · right
    by_contra! absent
    exact (not_lt_of_ge (cross_missing G separate left right absent)) budget
  · left
    by_contra! missing
    exact separate (disjoint_left.mpr missing)

#print axioms join

end Erdos556External.EvenDeficitBridge
