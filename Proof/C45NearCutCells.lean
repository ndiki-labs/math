module
import all C45NearCut

namespace Erdos556External.C45NearCutCells
set_option autoImplicit false

private theorem ready {a t b d h j c : Nat}
    (size : 3≤a ∧ b<6*((d-t)+1) ∧ 5≤d-t)
    (room : 10+h/(a-1)<t ∧ a+2≤42 ∧ 42-a-1+2+c≤t)
    (hamilton : ∀ z : Fin (a/2+1),d-t≤z.val → 2*j<(a-1-z.val)*z.val)
    (rank : ∀ i : Fin (42-a-1),2*(h/(t-2-(42-a-1)+i.val+1))+i.val<a-1)
    (budgets : h≤j+c+1 ∧ a+3≤d-t+(a-c) ∧ a+(42-a-1)+3≤2*a)
    (bulk : ∀ q : Fin 3,1≤q.val → a+(42-a-q.val)+3≤2*(d-t+(42-a-q.val)+2)) :
    C45NearCut.Ready a t b d h j c := by
  refine ⟨size.1,size.2.1,size.2.2,room.1,room.2.1,room.2.2,?_,?_,budgets.1,budgets.2.1,?_,budgets.2.2⟩
  · intro z lo hi
    exact hamilton ⟨z,by omega⟩ lo
  · intro i hi
    exact rank ⟨i,hi⟩
  intro q lo hi
  exact bulk ⟨q,by omega⟩ lo

theorem order92_1 : C45NearCut.Ready 33 17 42 30 127 123 3 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order92_1

theorem order118_2 : C45NearCut.Ready 32 18 68 33 110 110 0 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order118_2

end Erdos556External.C45NearCutCells
