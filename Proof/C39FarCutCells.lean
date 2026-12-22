module
import all C39FarCut

namespace Erdos556External.C39FarCutCells
set_option autoImplicit false

private theorem ready {a t b d h lower k : Nat}
    (sizes : 3≤a ∧ (k=5 ∨ k=6) ∧ b<k*((d-t)+1) ∧ 2≤d-t)
    (mode : (lower=2 ∧ 4+h/(a-1)<t) ∨
      (lower=3 ∧ 12+h/(a-1)<t ∧ 6≤d-t ∧ b<6*(d-t)))
    (room : a+C39FarCut.reach k≤36 ∧ 36-a-lower+2≤t)
    (hamilton : ∀ z : Fin (a/2+1),d-t≤z.val → 2*h<(a-1-z.val)*z.val)
    (rank : ∀ j : Fin (36-a-lower),2*(h/(t-2-(36-a-lower)+j.val+1))+j.val<a-1) :
    C39FarCut.Ready a t b d h lower k := by
  refine ⟨sizes.1,sizes.2.1,sizes.2.2.1,sizes.2.2.2,mode,room.1,room.2,?_,?_⟩
  · intro z lower upper
    exact hamilton ⟨z,by omega⟩ lower
  intro j hj
  exact rank ⟨j,hj⟩

theorem order78_1 : C39FarCut.Ready 25 16 37 28 60 2 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order78_1

theorem order78_2 : C39FarCut.Ready 24 17 37 28 60 2 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order78_2

theorem order92_3 : C39FarCut.Ready 18 17 57 28 2 3 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order92_3

theorem order93_4 : C39FarCut.Ready 19 17 57 28 10 3 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order93_4

theorem order94_5 : C39FarCut.Ready 19 16 59 28 1 3 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order94_5

theorem order94_6 : C39FarCut.Ready 20 17 57 28 19 2 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order94_6

theorem order94_7 : C39FarCut.Ready 21 17 56 28 20 2 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order94_7

theorem order95_8 : C39FarCut.Ready 20 17 58 28 29 3 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order95_8

theorem order95_9 : C39FarCut.Ready 21 17 57 28 29 2 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order95_9

theorem order96_10 : C39FarCut.Ready 21 17 58 28 39 3 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order96_10

theorem order96_11 : C39FarCut.Ready 22 17 57 28 40 2 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order96_11

theorem order97_12 : C39FarCut.Ready 22 16 59 29 27 2 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order97_12

theorem order97_13 : C39FarCut.Ready 22 17 58 29 49 3 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order97_13

theorem order97_14 : C39FarCut.Ready 23 17 57 29 51 2 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order97_14

theorem order98_15 : C39FarCut.Ready 23 16 59 29 37 2 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order98_15

theorem order98_16 : C39FarCut.Ready 23 17 58 29 60 3 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order98_16

theorem order98_17 : C39FarCut.Ready 24 17 57 29 63 2 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order98_17

theorem order99_18 : C39FarCut.Ready 24 16 59 29 48 2 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order99_18

theorem order100_19 : C39FarCut.Ready 25 16 59 29 60 2 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order100_19

end Erdos556External.C39FarCutCells
