module
import all C39NearCut

namespace Erdos556External.C39NearCutCells
set_option autoImplicit false

private theorem ready {a t b d h j c contacts : Nat}
    (size : 3≤a ∧ b<contacts*((d-t)+1) ∧ 5≤d-t ∧ contacts≤d-t+1)
    (room : 2*(contacts-1)+h/(a-1)<t ∧ a+2≤36 ∧ 36-a-1+2+c≤t)
    (hamilton : ∀ z : Fin (a/2+1),d-t≤z.val → 2*j<(a-1-z.val)*z.val)
    (rank : ∀ i : Fin (36-a-1),2*(h/(t-2-(36-a-1)+i.val+1))+i.val<a-1)
    (budgets : h≤j+c+1 ∧ a+3≤d-t+(a-c) ∧ a+(36-a-1)+3≤2*a)
    (bulk : ∀ q : Fin 3,1≤q.val → a+(36-a-q.val)+3≤2*(d-t+(36-a-q.val)+2)) :
    C39NearCut.Ready a t b d h j c contacts := by
  refine ⟨size.1,size.2.1,size.2.2.1,size.2.2.2,room.1,room.2.1,room.2.2,?_,?_,budgets.1,budgets.2.1,?_,budgets.2.2⟩
  · intro z lo hi
    exact hamilton ⟨z,by omega⟩ lo
  · intro i hi
    exact rank ⟨i,hi⟩
  intro q lo hi
  exact bulk ⟨q,by omega⟩ lo

theorem order79_1 : C39NearCut.Ready 29 13 37 29 73 73 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order79_1

theorem order80_2 : C39NearCut.Ready 27 16 37 29 87 84 2 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order80_2

theorem order81_3 : C39NearCut.Ready 26 17 38 27 78 74 3 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order81_3

theorem order83_4 : C39NearCut.Ready 26 17 40 26 65 65 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order83_4

theorem order98_5 : C39NearCut.Ready 26 17 55 29 75 75 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order98_5

theorem order99_6 : C39NearCut.Ready 26 17 56 29 82 77 4 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order99_6

theorem order99_7 : C39NearCut.Ready 27 17 55 29 90 83 6 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order99_7

theorem order100_8 : C39NearCut.Ready 26 16 58 29 64 64 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order100_8

theorem order101_9 : C39NearCut.Ready 26 16 59 29 73 73 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order101_9

theorem order101_10 : C39NearCut.Ready 27 16 58 29 78 78 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order101_10

theorem order102_11 : C39NearCut.Ready 27 16 59 29 87 84 2 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order102_11

theorem order103_12 : C39NearCut.Ready 27 17 59 30 86 84 1 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order103_12

theorem order108_13 : C39NearCut.Ready 19 19 70 30 2 2 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order108_13

theorem order108_14 : C39NearCut.Ready 23 19 66 30 58 58 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order108_14

theorem order108_15 : C39NearCut.Ready 19 20 69 30 21 21 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order108_15

theorem order112_16 : C39NearCut.Ready 25 19 68 31 73 71 1 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order112_16

theorem order112_17 : C39NearCut.Ready 19 20 73 31 7 7 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order112_17

theorem order112_18 : C39NearCut.Ready 23 20 69 31 63 60 2 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order112_18

theorem order113_19 : C39NearCut.Ready 19 20 74 31 4 4 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order113_19

theorem order113_20 : C39NearCut.Ready 19 21 73 31 23 23 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order113_20

theorem order116_21 : C39NearCut.Ready 25 20 71 32 79 71 7 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order116_21

theorem order117_22 : C39NearCut.Ready 25 20 72 32 75 71 3 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order117_22

theorem order117_23 : C39NearCut.Ready 19 21 77 32 9 9 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order117_23

theorem order118_24 : C39NearCut.Ready 19 21 78 32 6 6 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order118_24

theorem order118_25 : C39NearCut.Ready 19 22 77 32 25 25 0 8 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order118_25

theorem order122_26 : C39NearCut.Ready 19 22 81 33 10 10 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order122_26

theorem order127_27 : C39NearCut.Ready 19 23 85 34 9 9 0 8 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order127_27

end Erdos556External.C39NearCutCells
