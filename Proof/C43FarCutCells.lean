module
import all C43FarCut

namespace Erdos556External.C43FarCutCells
set_option autoImplicit false

private theorem ready {a t b d h lower k : Nat}
    (sizes : 3≤a ∧ (k=5 ∨ k=6) ∧ b<k*((d-t)+1) ∧ 2≤d-t)
    (mode : (lower=2 ∧ 4+h/(a-1)<t) ∨
      (lower=3 ∧ 12+h/(a-1)<t ∧ 6≤d-t ∧ b<6*(d-t)))
    (room : a+C43FarCut.reach k≤40 ∧ 40-a-lower+2≤t)
    (hamilton : ∀ z : Fin (a/2+1),d-t≤z.val → 2*h<(a-1-z.val)*z.val)
    (rank : ∀ j : Fin (40-a-lower),2*(h/(t-2-(40-a-lower)+j.val+1))+j.val<a-1) :
    C43FarCut.Ready a t b d h lower k := by
  refine ⟨sizes.1,sizes.2.1,sizes.2.2.1,sizes.2.2.2,mode,room.1,room.2,?_,?_⟩
  · intro z lower upper
    exact hamilton ⟨z,by omega⟩ lower
  intro j hj
  exact rank ⟨j,hj⟩

theorem order104_1 : C43FarCut.Ready 21 18 65 30 8 3 6 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order104_1

theorem order108_2 : C43FarCut.Ready 25 17 66 31 25 2 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order108_2

theorem order109_3 : C43FarCut.Ready 26 18 65 31 63 2 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order109_3

theorem order109_4 : C43FarCut.Ready 27 18 64 31 66 2 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order109_4

theorem order110_5 : C43FarCut.Ready 27 18 65 31 77 2 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order110_5

theorem order111_6 : C43FarCut.Ready 23 19 69 31 27 2 6 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order111_6

end Erdos556External.C43FarCutCells
