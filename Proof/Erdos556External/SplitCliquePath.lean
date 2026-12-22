module
import all Erdos556External.UniformAlternating

/-! Private #556, Christian Hissibini.
r85 IMPAIRS-SEPARATIONS-ET-CHEMINS.md, raccord through T: the unused W
vertices can be placed among unused D vertices. D is a clique and D-W is
complete; no edge inside W is required. This constructs the actual path.
-/
namespace Erdos556External.SplitCliquePath

open Erdos556

def vertex {N d w : Nat} (room : w ≤ d) (D : Fin d → Fin N) (W : Fin w → Fin N)
    (i : Fin (d+w)) : Fin N :=
  if early : i.val < 2*w then
    if even : i.val%2=0 then W ⟨i.val/2,by omega⟩
    else D ⟨i.val/2,by omega⟩
  else D ⟨i.val-w,by omega⟩

theorem injective {N d w : Nat} (room : w ≤ d) (D : Fin d → Fin N) (W : Fin w → Fin N)
    (di : Function.Injective D) (wi : Function.Injective W) (apart : ∀ i j,D i ≠ W j) :
    Function.Injective (vertex room D W) := by
  intro i j same
  by_cases ei : i.val < 2*w
  · by_cases ej : j.val < 2*w
    · by_cases pi : i.val%2=0
      · by_cases pj : j.val%2=0
        · simp only [vertex,ei,ej,pi,pj,dite_eq_left,dite_eq_right] at same
          have equal : i.val/2=j.val/2 := congrArg (fun k : Fin w => k.val) (wi same)
          exact Fin.ext (by omega)
        · simp only [vertex,ei,ej,pi,pj,dite_eq_left,dite_eq_right] at same
          exact False.elim (apart _ _ same.symm)
      · by_cases pj : j.val%2=0
        · simp only [vertex,ei,ej,pi,pj,dite_eq_left,dite_eq_right] at same
          exact False.elim (apart _ _ same)
        · simp only [vertex,ei,ej,pi,pj,dite_eq_left,dite_eq_right] at same
          have equal : i.val/2=j.val/2 := congrArg (fun k : Fin d => k.val) (di same)
          exact Fin.ext (by omega)
    · by_cases pi : i.val%2=0
      · simp only [vertex,ei,ej,pi,dite_eq_left,dite_eq_right] at same
        exact False.elim (apart _ _ same.symm)
      · simp only [vertex,ei,ej,pi,dite_eq_left,dite_eq_right] at same
        have equal : i.val/2=j.val-w := congrArg (fun k : Fin d => k.val) (di same)
        exact Fin.ext (by omega)
  · by_cases ej : j.val < 2*w
    · by_cases pj : j.val%2=0
      · simp only [vertex,ei,ej,pj,dite_eq_left,dite_eq_right] at same
        exact False.elim (apart _ _ same)
      · simp only [vertex,ei,ej,pj,dite_eq_left,dite_eq_right] at same
        have equal : i.val-w=j.val/2 := congrArg (fun k : Fin d => k.val) (di same)
        exact Fin.ext (by omega)
    · simp only [vertex,ei,ej,dite_eq_left,dite_eq_right] at same
      have equal : i.val-w=j.val-w := congrArg (fun k : Fin d => k.val) (di same)
      exact Fin.ext (by omega)

theorem form_path {N d w : Nat} (room : w ≤ d) (D : Fin d → Fin N) (W : Fin w → Fin N)
    (di : Function.Injective D) (wi : Function.Injective W) (apart : ∀ i j,D i ≠ W j)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (clique : ∀ i j,i ≠ j → colour (D i) (D j)=c)
    (cut : ∀ i j,colour (D i) (W j)=c) :
    ∃ path : OddWindows.Path (fun x y => colour x y=c) (d+w),
      ∀ i,path.vertex i=vertex room D W i := by
  have inj := injective room D W di wi apart
  refine ⟨⟨vertex room D W,inj,?_⟩,fun _ => rfl⟩
  intro i
  change colour (vertex room D W ⟨i.val,by omega⟩) (vertex room D W ⟨i.val+1,by omega⟩)=c
  by_cases early : i.val < 2*w
  · by_cases even : i.val%2=0
    · have nextEarly : i.val+1 < 2*w := by omega
      have nextOdd : (i.val+1)%2 ≠ 0 := by omega
      simp only [vertex,early,nextEarly,even,nextOdd,dite_eq_left,dite_eq_right]
      exact (symmetric _ _).trans (cut _ _)
    · by_cases nextEarly : i.val+1 < 2*w
      · have nextEven : (i.val+1)%2=0 := by omega
        simp only [vertex,early,nextEarly,even,nextEven,dite_eq_left,dite_eq_right]
        exact cut _ _
      · simp only [vertex,early,nextEarly,even,dite_eq_left,dite_eq_right]
        apply clique
        intro same
        have equal : i.val/2=i.val+1-w := congrArg (fun k : Fin d => k.val) same
        omega
  · have nextEarly : ¬ i.val+1 < 2*w := by omega
    simp only [vertex,early,nextEarly,dite_eq_left,dite_eq_right]
    apply clique
    intro same
    have equal : i.val-w=i.val+1-w := congrArg (fun k : Fin d => k.val) same
    omega

theorem last {N d w : Nat} (positive : 0 < d) (room : w ≤ d)
    (D : Fin d → Fin N) (W : Fin w → Fin N) :
    vertex room D W ⟨d+w-1,by omega⟩=D ⟨d-1,by omega⟩ := by
  by_cases early : d+w-1 < 2*w
  · have odd : (d+w-1)%2 ≠ 0 := by omega
    have half : (d+w-1)/2=d-1 := by omega
    simp [vertex,early,odd,half]
  · have index : d+w-1-w=d-1 := by omega
    simp [vertex,early,index]

#check injective
#print axioms injective
#check form_path
#print axioms form_path
#check last
#print axioms last

end Erdos556External.SplitCliquePath
