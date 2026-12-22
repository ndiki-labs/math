module
import all EvenSeparatorInsertion
import all Erdos556External.CutEdgeBudget
import all Erdos556External.EdgeDeficitBudget

/-! Private Erdős #556 collaboration under Christian Hissibini.
Recruit a genuine edge for a separator contact. The ranked cross
deficit and the missing pairs in an independent neighborhood are
charged to disjoint parts of the same budget. -/
namespace Erdos556External.C48SplitAnchor

open RamseyC9 Finset EvenSeparatorInsertion
open scoped Classical
set_option autoImplicit false

private theorem missing_mono {n : Nat} (G : Graph n) {X A : Finset (Fin n)} (within : X ⊆ A) :
    (EdgeDeficitBudget.missing G).edgeCountIn X.toList ≤
      (EdgeDeficitBudget.missing G).edgeCountIn A.toList := by
  classical
  let D := EdgeDeficitBudget.missing G
  let Y := A.toList.filter (fun x => decide (x∈X))
  have same : X.toList.Perm Y := by
    apply (List.perm_ext_iff_of_nodup X.nodup_toList (A.nodup_toList.filter _)).mpr
    intro x
    constructor
    · intro h
      have hx := Finset.mem_toList.mp h
      exact List.mem_filter.mpr ⟨Finset.mem_toList.mpr (within hx),decide_eq_true hx⟩
    · intro h
      exact Finset.mem_toList.mpr (of_decide_eq_true (List.mem_filter.mp h).2)
  rw [D.edgeCountIn_perm same]
  exact EdgeDeficitBudget.sublist_edges D (List.filter_sublist (p := fun x => decide (x∈X)))

theorem anchor {n : Nat} (G : Graph n) (A used : Finset (Fin n)) (z : Fin n)
    {rank internal cross : Nat}
    (inside : (EdgeDeficitBudget.missing G).edgeCountIn A.toList≤internal)
    (outside : rank*(missed G A z).card≤cross)
    (test : ∀ m,m≤A.card → rank*m≤cross → internal<Nat.choose (A.card-m-used.card) 2) :
    ∃ x∈A,∃ y∈A,x∉used ∧ y∉used ∧ G.Adj z x ∧ G.Adj z y ∧ G.Adj x y := by
  classical
  let W := A.filter (G.Adj z) \ used
  have inA : W ⊆ A := fun x hx => (mem_filter.mp (mem_sdiff.mp hx).1).1
  have total := Finset.card_filter_add_card_filter_not (s:=A) (G.Adj z)
  change (A.filter (G.Adj z)).card + (missed G A z).card = A.card at total
  have remaining : A.card-(missed G A z).card-used.card ≤ W.card := by
    have cap := card_le_card (inter_subset_left : used ∩ A.filter (G.Adj z) ⊆ used)
    unfold W
    rw [card_sdiff]
    omega
  by_contra! absent
  have independent (x : Fin n) (hx : x ∈ W.toList) (y : Fin n) (hy : y ∈ W.toList) :
      ¬G.Adj x y := by
    obtain ⟨localX,usedX⟩ := mem_sdiff.mp (Finset.mem_toList.mp hx)
    obtain ⟨localY,usedY⟩ := mem_sdiff.mp (Finset.mem_toList.mp hy)
    obtain ⟨onX,atX⟩ := mem_filter.mp localX
    obtain ⟨onY,atY⟩ := mem_filter.mp localY
    exact absent x onX y onY usedX usedY atX atY
  have zero := CutEdgeBudget.independent_edges_zero G W.toList independent
  have full := EdgeDeficitBudget.edges_partition G W.toList W.nodup_toList
  rw [zero,Nat.zero_add,Finset.length_toList] at full
  have below := missing_mono G inA
  have chosen := Nat.choose_le_choose 2 remaining
  have excessive := test (missed G A z).card (by omega) outside
  omega

#print axioms anchor

end Erdos556External.C48SplitAnchor
