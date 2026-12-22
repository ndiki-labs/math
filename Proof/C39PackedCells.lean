module
import all C39PackedPaid

namespace Erdos556External.C39PackedCells
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

private theorem ready {a t b d h tracks : Nat}
    (bounds : 3≤a ∧ 0<tracks ∧ tracks+tracks≤d-t+1 ∧ tracks+tracks+h/(a-1)≤t ∧
      a+C39PackedPaid.reach tracks b≤36 ∧ 36-a-tracks+2≤t)
    (hamilton : ∀ z : Fin (a/2+1),d-t≤z.val → 2*h<(a-1-z.val)*z.val)
    (rank : ∀ j : Fin (36-a-tracks),2*(h/(t-2-(36-a-tracks)+j.val+1))+j.val<a-1) :
    C39PackedPaid.Ready a t b d h tracks := by
  obtain ⟨left,positive,stock,ports,length,space⟩ := bounds
  refine ⟨left,positive,stock,ports,length,space,?_,?_⟩
  · intro z lo hi
    exact hamilton ⟨z,by omega⟩ lo
  intro j hj
  exact rank ⟨j,hj⟩

theorem order92_1 : C39PackedPaid.Ready 17 17 58 28 5 4 :=
  ready (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms order92_1

theorem order93_2 : C39PackedPaid.Ready 18 17 58 28 12 4 :=
  ready (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms order93_2

theorem order94_3 : C39PackedPaid.Ready 19 17 58 28 20 4 :=
  ready (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms order94_3

theorem order108_4 : C39PackedPaid.Ready 18 20 70 30 9 5 :=
  ready (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms order108_4

theorem order113_5 : C39PackedPaid.Ready 17 21 75 31 0 5 :=
  ready (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms order113_5

theorem order113_6 : C39PackedPaid.Ready 18 21 74 31 11 5 :=
  ready (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms order113_6

theorem order118_7 : C39PackedPaid.Ready 17 22 79 32 2 5 :=
  ready (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms order118_7

theorem order118_8 : C39PackedPaid.Ready 18 22 78 32 13 5 :=
  ready (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms order118_8

end Erdos556External.C39PackedCells
