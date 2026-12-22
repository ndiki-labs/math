module
import all C47FarCut

namespace Erdos556External.C47FarCutCells
set_option autoImplicit false

private theorem ready {a t b d h lower : Nat}
    (sizes : 3≤a ∧ b<5*((d-t)+1) ∧ 2≤d-t)
    (mode : (lower=2 ∧ 4+h/(a-1)<t) ∨
      (lower=3 ∧ 12+h/(a-1)<t ∧ 6≤d-t ∧ b<6*(d-t)))
    (room : a+11≤44 ∧ 44-a-lower+2≤t)
    (hamilton : ∀ z : Fin (a/2+1),d-t≤z.val → 2*h<(a-1-z.val)*z.val)
    (rank : ∀ j : Fin (44-a-lower),2*(h/(t-2-(44-a-lower)+j.val+1))+j.val<a-1) :
    C47FarCut.Ready a t b d h lower := by
  refine ⟨sizes.1,sizes.2.1,sizes.2.2,mode,room.1,room.2,?_,?_⟩
  · intro z lower upper
    exact hamilton ⟨z,by omega⟩ lower
  intro j hj
  exact rank ⟨j,hj⟩

theorem order115 : C47FarCut.Ready 24 19 72 33 9 3 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem order121 : C47FarCut.Ready 30 19 72 34 84 2 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem order126 : C47FarCut.Ready 31 20 75 35 105 2 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order115
#print axioms order121
#print axioms order126
end Erdos556External.C47FarCutCells
