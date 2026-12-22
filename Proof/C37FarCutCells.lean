module
import all C37FarCut

namespace Erdos556External.C37FarCutCells
set_option autoImplicit false

private theorem ready {a t b d h lower k : Nat}
    (sizes : 3≤a ∧ (k=5 ∨ k=6) ∧ b<k*((d-t)+1) ∧ 2≤d-t)
    (mode : (lower=2 ∧ 4+h/(a-1)<t) ∨
      (lower=3 ∧ 12+h/(a-1)<t ∧ 6≤d-t ∧ b<6*(d-t)))
    (room : a+C37FarCut.reach k≤34 ∧ 34-a-lower+2≤t)
    (hamilton : ∀ z : Fin (a/2+1),d-t≤z.val → 2*h<(a-1-z.val)*z.val)
    (rank : ∀ j : Fin (34-a-lower),2*(h/(t-2-(34-a-lower)+j.val+1))+j.val<a-1) :
    C37FarCut.Ready a t b d h lower k := by
  refine ⟨sizes.1,sizes.2.1,sizes.2.2.1,sizes.2.2.2,mode,room.1,room.2,?_,?_⟩
  · intro z lower upper
    exact hamilton ⟨z,by omega⟩ lower
  intro j hj
  exact rank ⟨j,hj⟩

theorem order74_1 : C37FarCut.Ready 23 16 35 27 56 2 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order74_1

theorem order88_2 : C37FarCut.Ready 17 17 54 27 14 3 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order88_2

theorem order89_3 : C37FarCut.Ready 18 17 54 27 22 3 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order89_3

theorem order89_4 : C37FarCut.Ready 19 17 53 27 22 2 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order89_4

theorem order90_5 : C37FarCut.Ready 19 17 54 27 31 3 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order90_5

theorem order90_6 : C37FarCut.Ready 20 17 53 27 32 2 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order90_6

theorem order91_7 : C37FarCut.Ready 20 16 55 27 21 2 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order91_7

theorem order91_8 : C37FarCut.Ready 20 17 54 27 41 3 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order91_8

theorem order91_9 : C37FarCut.Ready 21 17 53 27 43 2 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order91_9

theorem order92_10 : C37FarCut.Ready 21 16 55 28 30 2 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order92_10

theorem order92_11 : C37FarCut.Ready 21 17 54 28 51 3 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order92_11

end Erdos556External.C37FarCutCells
