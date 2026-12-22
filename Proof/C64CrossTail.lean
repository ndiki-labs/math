module
import all Erdos556External.SelectedDegreeBudget

/-! Private Erdős #556 collaboration under Christian Hissibini.
The only crossing case in the C64 profile needs two fresh tail vertices
after a prefix of eight in the shore of order 63. -/
namespace Erdos556External.C64CrossTail

open RamseyC9 Finset
open scoped Classical BigOperators
set_option autoImplicit false

theorem two_tail_edge52 {n : Nat} (G : Graph n) (B X Y : Finset (Fin n))
    (insideX : X ⊆ B) (insideY : Y ⊆ B) (choices : 16 ≤ X.card)
    {misses : Nat} (remaining : 51 ≤ Y.card + misses)
    (budget : (EdgeDeficitBudget.missing G).edgeCountIn B.toList + 17*misses ≤ 678) :
    ∃ x∈X, ∃ y∈Y, G.Adj x y := by
  classical
  let D := EdgeDeficitBudget.missing G
  by_contra! absent
  obtain ⟨U,sub,sz⟩ := Finset.exists_subset_card_eq choices
  have inB (x : Fin n) (hx : x ∈ U.toList) : x ∈ B.toList :=
    mem_toList.mpr (insideX (sub (mem_toList.mp hx)))
  have paid := SelectedDegreeBudget.list_rows D B.toList U.toList
    B.nodup_toList U.nodup_toList inB
  have len : U.toList.length = 16 := (Finset.length_toList U).trans sz
  rw [len, show Nat.choose 16 2 = 120 by decide] at paid
  have each (x : Fin n) (hx : x ∈ U) : Y.card-1 ≤ D.degreeIn B.toList x := by
    have cover : Y.erase x ⊆ B.filter (D.Adj x) := by
      intro y hy
      obtain ⟨neq,onY⟩ := mem_erase.mp hy
      have notAdjacent := absent x (sub hx) y onY
      exact mem_filter.mpr ⟨insideY onY, by
        change x ≠ y ∧ ¬G.Adj x y
        exact ⟨neq.symm,notAdjacent⟩⟩
    have cnt := card_le_card cover
    have head : Y.card-1 ≤ (Y.erase x).card := by
      by_cases hits : x ∈ Y
      · rw [card_erase_of_mem hits]
      rw [erase_eq_of_notMem hits]
      omega
    apply head.trans
    apply cnt.trans
    unfold Graph.degreeIn
    rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup (B.nodup_toList.filter _),
      List.toFinset_filter,toList_toFinset]
    simp only [decide_eq_true_eq,le_refl]
  have bill : 16*(Y.card-1) ≤ (U.toList.map (D.degreeIn B.toList)).sum := by
    rw [←List.sum_toFinset _ U.nodup_toList,toList_toFinset]
    calc
      16*(Y.card-1) = ∑ _ ∈ U, (Y.card-1) := by
        rw [Finset.sum_const_nat (fun _ _ => rfl),sz]
      _ ≤ ∑ z ∈ U, D.degreeIn B.toList z := Finset.sum_le_sum each
  change D.edgeCountIn B.toList + 17*misses ≤ 678 at budget
  omega

#print axioms two_tail_edge52

theorem two_tail_edge53 {n : Nat} (G : Graph n) (B X Y : Finset (Fin n))
    (insideX : X ⊆ B) (insideY : Y ⊆ B) (choices : 17 ≤ X.card)
    {misses : Nat} (remaining : 51 ≤ Y.card + misses)
    (budget : (EdgeDeficitBudget.missing G).edgeCountIn B.toList + 17*misses ≤ 610) :
    ∃ x∈X, ∃ y∈Y, G.Adj x y := by
  classical
  let D := EdgeDeficitBudget.missing G
  by_contra! absent
  obtain ⟨U,sub,sz⟩ := Finset.exists_subset_card_eq choices
  have inB (x : Fin n) (hx : x ∈ U.toList) : x ∈ B.toList :=
    mem_toList.mpr (insideX (sub (mem_toList.mp hx)))
  have paid := SelectedDegreeBudget.list_rows D B.toList U.toList
    B.nodup_toList U.nodup_toList inB
  have len : U.toList.length = 17 := (Finset.length_toList U).trans sz
  rw [len, show Nat.choose 17 2 = 136 by decide] at paid
  have each (x : Fin n) (hx : x ∈ U) : Y.card-1 ≤ D.degreeIn B.toList x := by
    have cover : Y.erase x ⊆ B.filter (D.Adj x) := by
      intro y hy
      obtain ⟨neq,onY⟩ := mem_erase.mp hy
      have notAdjacent := absent x (sub hx) y onY
      exact mem_filter.mpr ⟨insideY onY, by
        change x ≠ y ∧ ¬G.Adj x y
        exact ⟨neq.symm,notAdjacent⟩⟩
    have cnt := card_le_card cover
    have head : Y.card-1 ≤ (Y.erase x).card := by
      by_cases hits : x ∈ Y
      · rw [card_erase_of_mem hits]
      rw [erase_eq_of_notMem hits]
      omega
    apply head.trans
    apply cnt.trans
    unfold Graph.degreeIn
    rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup (B.nodup_toList.filter _),
      List.toFinset_filter,toList_toFinset]
    simp only [decide_eq_true_eq,le_refl]
  have bill : 17*(Y.card-1) ≤ (U.toList.map (D.degreeIn B.toList)).sum := by
    rw [←List.sum_toFinset _ U.nodup_toList,toList_toFinset]
    calc
      17*(Y.card-1) = ∑ _ ∈ U, (Y.card-1) := by
        rw [Finset.sum_const_nat (fun _ _ => rfl),sz]
      _ ≤ ∑ z ∈ U, D.degreeIn B.toList z := Finset.sum_le_sum each
  change D.edgeCountIn B.toList + 17*misses ≤ 610 at budget
  omega

#print axioms two_tail_edge53

end Erdos556External.C64CrossTail
