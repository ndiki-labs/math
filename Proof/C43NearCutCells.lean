module
import all C43NearCut

namespace Erdos556External.C43NearCutCells
set_option autoImplicit false

private theorem ready {a t b d h j c contacts : Nat}
    (size : 3≤a ∧ b<contacts*((d-t)+1) ∧ 5≤d-t ∧ contacts≤d-t+1)
    (room : 2*(contacts-1)+h/(a-1)<t ∧ a+2≤40 ∧ 40-a-1+2+c≤t)
    (hamilton : ∀ z : Fin (a/2+1),d-t≤z.val → 2*j<(a-1-z.val)*z.val)
    (rank : ∀ i : Fin (40-a-1),2*(h/(t-2-(40-a-1)+i.val+1))+i.val<a-1)
    (budgets : h≤j+c+1 ∧ a+3≤d-t+(a-c) ∧ a+(40-a-1)+3≤2*a)
    (bulk : ∀ q : Fin 3,1≤q.val → a+(40-a-q.val)+3≤2*(d-t+(40-a-q.val)+2)) :
    C43NearCut.Ready a t b d h j c contacts := by
  refine ⟨size.1,size.2.1,size.2.2.1,size.2.2.2,room.1,room.2.1,room.2.2,?_,?_,budgets.1,budgets.2.1,?_,budgets.2.2⟩
  · intro z lo hi
    exact hamilton ⟨z,by omega⟩ lo
  · intro i hi
    exact rank ⟨i,hi⟩
  intro q lo hi
  exact bulk ⟨q,by omega⟩ lo

theorem order89_1 : C43NearCut.Ready 31 17 41 29 111 107 3 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order89_1

theorem order110_2 : C43NearCut.Ready 30 18 62 31 95 95 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order110_2

theorem order111_3 : C43NearCut.Ready 30 18 63 31 104 103 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order111_3

theorem order111_4 : C43NearCut.Ready 27 19 65 31 75 75 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order111_4

theorem order113_5 : C43NearCut.Ready 30 17 66 32 93 93 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order113_5

theorem order115_6 : C43NearCut.Ready 28 19 68 32 95 90 4 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order115_6

theorem order116_7 : C43NearCut.Ready 30 18 68 32 99 99 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order116_7

theorem order116_8 : C43NearCut.Ready 27 19 70 32 74 74 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order116_8

theorem order116_9 : C43NearCut.Ready 28 19 69 32 92 90 1 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order116_9

theorem order116_10 : C43NearCut.Ready 21 20 75 32 8 8 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order116_10

theorem order116_11 : C43NearCut.Ready 22 20 74 32 21 21 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order116_11

theorem order119_12 : C43NearCut.Ready 29 19 71 33 99 97 1 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order119_12

theorem order120_13 : C43NearCut.Ready 22 20 78 33 5 5 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order120_13

theorem order120_14 : C43NearCut.Ready 27 20 73 33 85 84 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order120_14

theorem order121_15 : C43NearCut.Ready 22 20 79 33 1 1 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order121_15

theorem order121_16 : C43NearCut.Ready 27 20 74 33 81 81 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order121_16

theorem order121_17 : C43NearCut.Ready 21 21 79 33 9 9 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order121_17

theorem order121_18 : C43NearCut.Ready 23 21 77 33 38 38 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order121_18

theorem order121_19 : C43NearCut.Ready 24 21 76 33 54 54 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order121_19

theorem order121_20 : C43NearCut.Ready 25 21 75 33 71 71 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order121_20

theorem order124_21 : C43NearCut.Ready 29 20 75 34 105 97 7 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order124_21

theorem order125_22 : C43NearCut.Ready 29 20 76 34 100 97 2 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order125_22

theorem order125_23 : C43NearCut.Ready 27 21 77 34 88 84 3 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order125_23

theorem order126_24 : C43NearCut.Ready 21 22 83 34 11 11 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order126_24

theorem order130_25 : C43NearCut.Ready 27 22 81 35 89 84 4 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order130_25

end Erdos556External.C43NearCutCells
