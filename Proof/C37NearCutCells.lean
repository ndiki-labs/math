module
import all C37NearCut

namespace Erdos556External.C37NearCutCells
set_option autoImplicit false

private theorem ready {a t b d h j c contacts : Nat}
    (size : 3≤a ∧ b<contacts*((d-t)+1) ∧ 5≤d-t ∧ contacts≤d-t+1)
    (room : 2*(contacts-1)+h/(a-1)<t ∧ a+2≤34 ∧ 34-a-1+2+c≤t)
    (hamilton : ∀ z : Fin (a/2+1),d-t≤z.val → 2*j<(a-1-z.val)*z.val)
    (rank : ∀ i : Fin (34-a-1),2*(h/(t-2-(34-a-1)+i.val+1))+i.val<a-1)
    (budgets : h≤j+c+1 ∧ a+3≤d-t+(a-c) ∧ (a+(34-a-1)+3≤2*a ∨ h≤j))
    (bulk : ∀ q : Fin 3,1≤q.val → a+(34-a-q.val)+3≤2*(d-t+(34-a-q.val)+2)) :
    C37NearCut.Ready a t b d h j c contacts := by
  refine ⟨size.1,size.2.1,size.2.2.1,size.2.2.2,room.1,room.2.1,room.2.2,?_,?_,budgets.1,budgets.2.1,?_,budgets.2.2⟩
  · intro z lo hi
    exact hamilton ⟨z,by omega⟩ lo
  · intro i hi
    exact rank ⟨i,hi⟩
  intro q lo hi
  exact bulk ⟨q,by omega⟩ lo

theorem order75_1 : C37NearCut.Ready 27 13 35 28 68 68 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order75_1

theorem order76_2 : C37NearCut.Ready 26 15 35 28 81 77 3 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order76_2

theorem order78_3 : C37NearCut.Ready 24 17 37 26 65 62 2 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order78_3

theorem order92_4 : C37NearCut.Ready 24 17 51 28 66 65 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order92_4

theorem order92_5 : C37NearCut.Ready 25 17 50 28 75 71 3 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order92_5

theorem order93_6 : C37NearCut.Ready 24 17 52 28 72 65 6 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order93_6

theorem order95_7 : C37NearCut.Ready 24 16 55 28 63 63 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order95_7

theorem order96_8 : C37NearCut.Ready 25 16 55 28 76 71 4 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order96_8

theorem order97_9 : C37NearCut.Ready 25 17 55 29 74 71 2 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order97_9

theorem order104_10 : C37NearCut.Ready 24 18 62 29 69 65 3 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order104_10

theorem order104_11 : C37NearCut.Ready 18 19 67 29 6 6 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order104_11

theorem order104_12 : C37NearCut.Ready 22 19 63 29 60 54 5 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order104_12

theorem order104_13 : C37NearCut.Ready 17 20 67 29 12 12 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order104_13

theorem order104_14 : C37NearCut.Ready 18 20 66 29 24 24 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order104_14

theorem order108_15 : C37NearCut.Ready 17 20 71 30 0 0 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order108_15

theorem order108_16 : C37NearCut.Ready 18 20 70 30 11 11 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order108_16

theorem order109_17 : C37NearCut.Ready 18 20 71 30 8 8 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order109_17

theorem order109_18 : C37NearCut.Ready 17 21 71 30 15 15 0 8 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order109_18

theorem order109_19 : C37NearCut.Ready 18 21 70 30 26 26 0 8 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order109_19

theorem order112_20 : C37NearCut.Ready 23 20 69 31 66 60 5 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order112_20

theorem order113_21 : C37NearCut.Ready 23 20 70 31 62 60 1 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order113_21

theorem order113_22 : C37NearCut.Ready 17 21 75 31 3 3 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order113_22

theorem order113_23 : C37NearCut.Ready 18 21 74 31 14 14 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order113_23

theorem order117_24 : C37NearCut.Ready 18 21 78 32 1 1 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order117_24

theorem order118_25 : C37NearCut.Ready 17 22 79 32 5 5 0 8 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order118_25

theorem order118_26 : C37NearCut.Ready 18 22 78 32 16 16 0 8 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order118_26

theorem order122_27 : C37NearCut.Ready 18 22 82 33 0 0 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order122_27

theorem order123_28 : C37NearCut.Ready 17 23 83 33 4 4 0 8 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order123_28

theorem order123_29 : C37NearCut.Ready 18 23 82 33 15 15 0 8 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order123_29

theorem order128_30 : C37NearCut.Ready 17 24 87 34 3 3 0 8 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order128_30

theorem order128_31 : C37NearCut.Ready 18 24 86 34 14 14 0 8 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order128_31

end Erdos556External.C37NearCutCells
