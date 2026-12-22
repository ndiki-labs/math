module
import all C45FarCut

namespace Erdos556External.C45FarCutCells
set_option autoImplicit false

private theorem ready {a t b d h lower : Nat}
    (sizes : 3≤a ∧ b<5*((d-t)+1) ∧ 2≤d-t)
    (mode : (lower=2 ∧ 4+h/(a-1)<t) ∨
      (lower=3 ∧ 12+h/(a-1)<t ∧ 6≤d-t ∧ b<6*(d-t)))
    (room : a+11≤42 ∧ 42-a-lower+2≤t)
    (hamilton : ∀ z : Fin (a/2+1),d-t≤z.val → 2*h<(a-1-z.val)*z.val)
    (rank : ∀ j : Fin (42-a-lower),2*(h/(t-2-(42-a-lower)+j.val+1))+j.val<a-1) :
    C45FarCut.Ready a t b d h lower := by
  refine ⟨sizes.1,sizes.2.1,sizes.2.2,mode,room.1,room.2,?_,?_⟩
  · intro z lower upper
    exact hamilton ⟨z,by omega⟩ lower
  intro j hj
  exact rank ⟨j,hj⟩

theorem order113_1 : C45FarCut.Ready 26 18 69 32 33 2 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order113_1

theorem order113_2 : C45FarCut.Ready 26 19 68 32 59 3 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order113_2

theorem order113_3 : C45FarCut.Ready 27 19 67 32 61 2 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order113_3

theorem order114_4 : C45FarCut.Ready 27 18 69 32 46 2 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order114_4

theorem order114_5 : C45FarCut.Ready 27 19 68 32 73 3 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order114_5

theorem order114_6 : C45FarCut.Ready 28 19 67 32 76 2 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order114_6

end Erdos556External.C45FarCutCells
