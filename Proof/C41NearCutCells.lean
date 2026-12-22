module
import all C41NearCut

namespace Erdos556External.C41NearCutCells
set_option autoImplicit false

private theorem ready {a t b d h j c contacts : Nat}
    (size : 3≤a ∧ b<contacts*((d-t)+1) ∧ 5≤d-t ∧ contacts≤d-t+1)
    (room : 2*(contacts-1)+h/(a-1)<t ∧ a+2≤38 ∧ 38-a-1+2+c≤t)
    (hamilton : ∀ z : Fin (a/2+1),d-t≤z.val → 2*j<(a-1-z.val)*z.val)
    (rank : ∀ i : Fin (38-a-1),2*(h/(t-2-(38-a-1)+i.val+1))+i.val<a-1)
    (budgets : h≤j+c+1 ∧ a+3≤d-t+(a-c) ∧ a+(38-a-1)+3≤2*a)
    (bulk : ∀ q : Fin 3,1≤q.val → a+(38-a-q.val)+3≤2*(d-t+(38-a-q.val)+2)) :
    C41NearCut.Ready a t b d h j c contacts := by
  refine ⟨size.1,size.2.1,size.2.2.1,size.2.2.2,room.1,room.2.1,room.2.2,?_,?_,budgets.1,budgets.2.1,?_,budgets.2.2⟩
  · intro z lo hi
    exact hamilton ⟨z,by omega⟩ lo
  · intro i hi
    exact rank ⟨i,hi⟩
  intro q lo hi
  exact bulk ⟨q,by omega⟩ lo

theorem order84_1 : C41NearCut.Ready 28 17 39 30 92 90 1 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order84_1

theorem order101_2 : C41NearCut.Ready 28 18 55 29 85 85 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order101_2

theorem order105_3 : C41NearCut.Ready 28 17 60 30 83 83 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order105_3

theorem order106_4 : C41NearCut.Ready 28 17 61 30 92 90 1 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order106_4

theorem order106_5 : C41NearCut.Ready 29 17 60 30 99 97 1 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order106_5

theorem order107_6 : C41NearCut.Ready 28 16 63 30 74 74 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order107_6

theorem order107_7 : C41NearCut.Ready 27 18 62 30 86 83 2 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order107_7

theorem order111_8 : C41NearCut.Ready 28 18 65 31 98 90 7 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order111_8

theorem order112_9 : C41NearCut.Ready 28 18 66 31 97 90 6 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order112_9

theorem order112_10 : C41NearCut.Ready 21 19 72 31 8 8 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order112_10

theorem order112_11 : C41NearCut.Ready 25 19 68 31 68 68 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order112_11

theorem order112_12 : C41NearCut.Ready 20 20 72 31 16 16 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order112_12

theorem order112_13 : C41NearCut.Ready 21 20 71 31 29 29 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order112_13

theorem order112_14 : C41NearCut.Ready 22 20 70 31 43 43 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order112_14

theorem order113_15 : C41NearCut.Ready 28 18 67 31 93 90 2 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order113_15

theorem order113_16 : C41NearCut.Ready 21 19 73 31 5 5 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order113_16

theorem order113_17 : C41NearCut.Ready 25 19 69 31 64 64 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order113_17

theorem order113_18 : C41NearCut.Ready 26 19 68 31 82 77 4 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order113_18

theorem order113_19 : C41NearCut.Ready 20 20 73 31 13 13 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order113_19

theorem order113_20 : C41NearCut.Ready 22 20 71 31 40 40 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order113_20

theorem order113_21 : C41NearCut.Ready 24 20 69 31 71 65 5 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order113_21

theorem order116_22 : C41NearCut.Ready 27 19 70 32 86 84 1 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order116_22

theorem order116_23 : C41NearCut.Ready 20 20 76 32 2 2 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order116_23

theorem order116_24 : C41NearCut.Ready 24 20 72 32 59 59 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order116_24

theorem order116_25 : C41NearCut.Ready 25 20 71 32 76 71 4 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order116_25

theorem order117_26 : C41NearCut.Ready 25 20 72 32 72 71 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order117_26

theorem order117_27 : C41NearCut.Ready 20 21 76 32 19 19 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order117_27

theorem order118_28 : C41NearCut.Ready 20 21 77 32 16 16 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order118_28

theorem order118_29 : C41NearCut.Ready 20 22 76 32 36 36 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order118_29

theorem order121_30 : C41NearCut.Ready 27 20 74 33 90 84 5 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order121_30

theorem order121_31 : C41NearCut.Ready 20 21 80 33 4 4 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order121_31

theorem order121_32 : C41NearCut.Ready 25 21 75 33 79 71 7 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order121_32

theorem order122_33 : C41NearCut.Ready 27 20 75 33 85 84 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order122_33

theorem order122_34 : C41NearCut.Ready 20 21 81 33 1 1 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order122_34

theorem order122_35 : C41NearCut.Ready 25 21 76 33 75 71 3 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order122_35

theorem order122_36 : C41NearCut.Ready 20 22 80 33 21 21 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order122_36

theorem order125_37 : C41NearCut.Ready 26 21 78 34 78 77 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order125_37

theorem order126_38 : C41NearCut.Ready 20 22 84 34 5 5 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order126_38

theorem order127_39 : C41NearCut.Ready 20 22 85 34 1 1 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order127_39

theorem order127_40 : C41NearCut.Ready 20 23 84 34 21 21 0 8 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order127_40

theorem order131_41 : C41NearCut.Ready 20 23 88 35 5 5 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order131_41

theorem order136_42 : C41NearCut.Ready 20 24 92 36 3 3 0 8 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order136_42

end Erdos556External.C41NearCutCells
