module
import all OddBelowRows
namespace Erdos556External.OddNext
open Erdos556 RamseyC9 EdgeDeficitBudget OddSmallSelection OddLower
open OddBelow (sparse_sum sum_le)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {m : Nat} {c : Col m} {b : Fin 3} {A B W Z X Y : Finset (V m)}

theorem bad_count (M : Graph (8*m+1)) (sub : X⊆W) (size : X.card=12)
    (cost : M.edgeCountIn W.toList≤90) (inner : ∀ x∈X,11≤M.degreeIn W.toList x) :
    (W.filter fun x=>16≤M.degreeIn W.toList x).card≤8 := by
  let f := M.degreeIn W.toList
  let S := W.filter fun x=>16≤f x
  let T := S∩X
  have low : T.card*16+(X.card-T.card)*11≤∑ x∈X,f x :=
    sparse_sum _ _ f Finset.inter_subset_right _ _
      (fun _ h=>(Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2)
      (fun _ h=>inner _ (Finset.mem_sdiff.mp h).1)
  have high := sum_le M sub
  rw [size,show Nat.choose 12 2=66 by decide] at high
  have around := rows M sub (Y:=S \ X)
    (fun _ h=>(Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1)
    (Finset.disjoint_left.mpr fun _ h k=>(Finset.mem_sdiff.mp k).2 h) inner
    (a:=11) (d:=16) (fun _ h=>(Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2)
  have split : T.card+(S \ X).card=S.card := by
    exact Finset.card_inter_add_card_sdiff S X
  change (∑ x∈X,f x)≤M.edgeCountIn W.toList+66 at high
  change S.card≤8
  omega

#print axioms bad_count
end Erdos556External.OddNext
