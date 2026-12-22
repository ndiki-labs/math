module
import all C37PackedPaid

namespace Erdos556External.C37PackedCells
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

private theorem ready {a t b d h tracks : Nat}
    (bounds : 3≤a ∧ 0<tracks ∧ tracks+tracks≤d-t+1 ∧ tracks+tracks+h/(a-1)≤t ∧
      a+C37PackedPaid.reach tracks b≤34 ∧ 34-a-tracks+2≤t)
    (hamilton : ∀ z : Fin (a/2+1),d-t≤z.val → 2*h<(a-1-z.val)*z.val)
    (rank : ∀ j : Fin (34-a-tracks),2*(h/(t-2-(34-a-tracks)+j.val+1))+j.val<a-1) :
    C37PackedPaid.Ready a t b d h tracks := by
  obtain ⟨left,positive,stock,ports,length,space⟩ := bounds
  refine ⟨left,positive,stock,ports,length,space,?_,?_⟩
  · intro z lo hi
    exact hamilton ⟨z,by omega⟩ lo
  intro j hj
  exact rank ⟨j,hj⟩

theorem order86_1 : C37PackedPaid.Ready 15 17 54 26 0 5 :=
  ready (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms order86_1

theorem order87_2 : C37PackedPaid.Ready 16 17 54 26 7 4 :=
  ready (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms order87_2

theorem order104_3 : C37PackedPaid.Ready 16 20 68 29 2 5 :=
  ready (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms order104_3

theorem order109_4 : C37PackedPaid.Ready 16 21 72 30 5 5 :=
  ready (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms order109_4

end Erdos556External.C37PackedCells
