module

import all EvenOrderedSeparator
import Mathlib.Data.List.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Private Erdős #556 collaboration under Christian Hissibini.
Retain the separator vertices of least missing cross degree. -/
namespace Erdos556External.SeparatorDeficitRank

open Finset
open scoped BigOperators
set_option autoImplicit false

theorem rank {α : Type} (S : Finset α) (weight : α→Nat) :
    ∃ f : Fin S.card↪α,(∀ i,f i∈S) ∧
      ∀ i,(i.val+1)*weight (f i)≤∑ x∈S,weight x := by
  classical
  let le (a b : α) : Bool := decide (weight b≤weight a)
  let L := S.toList.mergeSort le
  have permutation : L.Perm S.toList := List.mergeSort_perm _ _
  have Lcard : L.length=S.card := permutation.length_eq.trans (Finset.length_toList S)
  have once := permutation.nodup_iff.mpr S.nodup_toList
  have sortedB : L.Pairwise (fun a b=>le a b=true) :=
    List.pairwise_mergeSort (le:=le)
      (fun a b c ab bc=>by
        change decide (weight b≤weight a)=true at ab
        change decide (weight c≤weight b)=true at bc
        exact decide_eq_true (Nat.le_trans (of_decide_eq_true bc) (of_decide_eq_true ab)))
      (fun a b=>by simp only [le,Bool.or_eq_true_iff,decide_eq_true_eq];omega) _
  have ordered : L.Pairwise (fun a b=>weight b≤weight a) := by
    simpa only [le,decide_eq_true_eq] using sortedB
  let f (i : Fin S.card) : α := L[i.val]'(by rw [Lcard];exact i.isLt)
  have distinct : Function.Injective f := by
    intro i j eq
    exact Fin.ext (once.getElem_inj.mp eq)
  refine ⟨⟨f,distinct⟩,?_,?_⟩
  · intro i
    exact mem_toList.mp (permutation.mem_iff.mp (List.getElem_mem (l:=L) (by rw [Lcard];exact i.isLt)))
  intro i
  let P := (L.take (i.val+1)).toFinset
  have boundOn (x : α) (hx : x∈P) : weight (f i)≤weight x := by
    obtain ⟨j,hj,named⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
    rw [List.length_take] at hj
    have jj : j<L.length := Nat.lt_of_lt_of_le hj (Nat.min_le_right _ _)
    have ji : i.val<L.length := by rw [Lcard];exact i.isLt
    have upper : j≤i.val := by omega
    have eq : L[j]'jj=x := (List.getElem_take ..).symm.trans named
    by_cases same : j=i.val
    · subst j
      exact Nat.le_of_eq (congrArg weight eq)
    rw [←eq]
    exact List.pairwise_iff_getElem.mp ordered j i.val jj ji (by omega)
  have included : P⊆S := by
    intro a ha
    exact mem_toList.mp (permutation.mem_iff.mp ((List.take_sublist _ _).subset (List.mem_toFinset.mp ha)))
  have size : P.card=i.val+1 := by
    rw [show P=(L.take (i.val+1)).toFinset from rfl,
      List.toFinset_card_of_nodup (once.sublist (List.take_sublist _ _)),
      List.length_take,Nat.min_eq_left (by rw [Lcard];have := i.isLt;omega)]
  have nsmul := card_nsmul_le_sum P weight (weight (f i)) boundOn
  change P.card*weight (f i)≤∑ x∈P,weight x at nsmul
  rw [size] at nsmul
  exact nsmul.trans (sum_le_sum_of_subset_of_nonneg included (fun _ _ _=>Nat.zero_le _))

#print axioms rank
end Erdos556External.SeparatorDeficitRank
