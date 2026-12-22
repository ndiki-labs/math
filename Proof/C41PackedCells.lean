module
import all C41PackedPaid

namespace Erdos556External.C41PackedCells
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

private theorem ready {a t b d h tracks : Nat}
    (bounds : 3≤a ∧ 0<tracks ∧ tracks+tracks≤d-t+1 ∧ tracks+tracks+h/(a-1)≤t ∧
      a+C41PackedPaid.reach tracks b≤38 ∧ 38-a-tracks+2≤t)
    (hamilton : ∀ z : Fin (a/2+1),d-t≤z.val → 2*h<(a-1-z.val)*z.val)
    (rank : ∀ j : Fin (38-a-tracks),2*(h/(t-2-(38-a-tracks)+j.val+1))+j.val<a-1) :
    C41PackedPaid.Ready a t b d h tracks := by
  obtain ⟨left,positive,stock,ports,length,space⟩ := bounds
  refine ⟨left,positive,stock,ports,length,space,?_,?_⟩
  · intro z lo hi
    exact hamilton ⟨z,by omega⟩ lo
  intro j hj
  exact rank ⟨j,hj⟩

theorem order98_1 : C41PackedPaid.Ready 19 17 62 29 0 4 :=
  ready (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms order98_1

theorem order101_2 : C41PackedPaid.Ready 22 18 61 29 49 5 :=
  ready (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms order101_2

theorem order112_3 : C41PackedPaid.Ready 19 20 73 31 4 5 :=
  ready (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms order112_3

theorem order113_4 : C41PackedPaid.Ready 19 20 74 31 1 5 :=
  ready (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms order113_4

theorem order113_5 : C41PackedPaid.Ready 18 21 74 31 8 4 :=
  ready (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms order113_5

theorem order113_6 : C41PackedPaid.Ready 19 21 73 31 20 5 :=
  ready (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms order113_6

theorem order113_7 : C41PackedPaid.Ready 20 21 72 31 33 5 :=
  ready (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms order113_7

theorem order117_8 : C41PackedPaid.Ready 19 21 77 32 7 5 :=
  ready (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms order117_8

theorem order118_9 : C41PackedPaid.Ready 19 21 78 32 4 5 :=
  ready (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms order118_9

theorem order118_10 : C41PackedPaid.Ready 17 22 79 32 0 5 :=
  ready (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms order118_10

theorem order118_11 : C41PackedPaid.Ready 18 22 78 32 11 5 :=
  ready (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms order118_11

theorem order118_12 : C41PackedPaid.Ready 19 22 77 32 23 5 :=
  ready (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms order118_12

theorem order122_13 : C41PackedPaid.Ready 19 22 81 33 9 5 :=
  ready (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms order122_13

theorem order127_14 : C41PackedPaid.Ready 19 23 85 34 9 6 :=
  ready (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms order127_14

end Erdos556External.C41PackedCells
