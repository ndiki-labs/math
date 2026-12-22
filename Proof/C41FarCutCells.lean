module
import all C41FarCut

namespace Erdos556External.C41FarCutCells
set_option autoImplicit false

private theorem ready {a t b d h lower k : Nat}
    (sizes : 3≤a ∧ (k=5 ∨ k=6) ∧ b<k*((d-t)+1) ∧ 2≤d-t)
    (mode : (lower=2 ∧ 4+h/(a-1)<t) ∨
      (lower=3 ∧ 12+h/(a-1)<t ∧ 6≤d-t ∧ b<6*(d-t)))
    (room : a+C41FarCut.reach k≤38 ∧ 38-a-lower+2≤t)
    (hamilton : ∀ z : Fin (a/2+1),d-t≤z.val → 2*h<(a-1-z.val)*z.val)
    (rank : ∀ j : Fin (38-a-lower),2*(h/(t-2-(38-a-lower)+j.val+1))+j.val<a-1) :
    C41FarCut.Ready a t b d h lower k := by
  refine ⟨sizes.1,sizes.2.1,sizes.2.2.1,sizes.2.2.2,mode,room.1,room.2,?_,?_⟩
  · intro z lower upper
    exact hamilton ⟨z,by omega⟩ lower
  intro j hj
  exact rank ⟨j,hj⟩

theorem order99_1 : C41FarCut.Ready 20 17 62 29 8 3 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order99_1

theorem order100_2 : C41FarCut.Ready 21 17 62 29 17 3 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order100_2

theorem order101_3 : C41FarCut.Ready 22 17 62 29 27 3 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order101_3

theorem order101_4 : C41FarCut.Ready 23 17 61 29 27 2 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order101_4

theorem order101_5 : C41FarCut.Ready 23 18 60 29 50 3 6 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order101_5

theorem order101_6 : C41FarCut.Ready 24 18 59 29 53 2 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order101_6

theorem order102_7 : C41FarCut.Ready 23 17 62 30 37 3 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order102_7

theorem order102_8 : C41FarCut.Ready 24 17 61 30 38 2 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order102_8

theorem order103_9 : C41FarCut.Ready 24 16 63 30 24 2 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order103_9

theorem order103_10 : C41FarCut.Ready 24 17 62 30 48 3 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order103_10

theorem order103_11 : C41FarCut.Ready 25 17 61 30 50 2 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order103_11

theorem order104_12 : C41FarCut.Ready 25 17 62 30 60 3 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order104_12

theorem order105_13 : C41FarCut.Ready 26 17 62 30 73 2 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order105_13

theorem order107_14 : C41FarCut.Ready 19 19 69 30 1 2 6 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order107_14

theorem order107_15 : C41FarCut.Ready 20 19 68 30 13 2 6 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order107_15

theorem order107_16 : C41FarCut.Ready 21 19 67 30 26 2 6 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order107_16

theorem order107_17 : C41FarCut.Ready 22 19 66 30 40 2 6 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order107_17

end Erdos556External.C41FarCutCells
