module
import all C47NearCut

namespace Erdos556External.C47NearCutCell
set_option autoImplicit false

theorem order126 : C47NearCut.Ready 33 20 73 35 134 127 6 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,?_,?_,by decide,
    by decide,?_,by decide⟩
  · intro z lo hi
    have check : ∀ v : Fin 17,15≤v.val → 2*127<(33-1-v.val)*v.val := by decide +kernel
    exact check ⟨z,by omega⟩ lo
  · intro i hi
    have check : ∀ v : Fin 10,2*(134/(20-2-(44-33-1)+v.val+1))+v.val<33-1 := by decide +kernel
    exact check ⟨i,hi⟩
  intro q lo hi
  omega

#print axioms order126
end Erdos556External.C47NearCutCell
