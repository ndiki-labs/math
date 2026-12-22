module
import all Erdos556External.CliqueInsertionAnchors

/-! Private #556, Christian Hissibini.
r85 IMPAIRS-SEPARATIONS-ET-CHEMINS.md, "Un raccord à travers T quand d≤m".
The real blocks are W_left,X,W_right,D_separator. Consecutive blocks are
joined by D-W edges. All three families are disjoint, anchors are fresh.
-/
namespace Erdos556External.RedReservoirBlocks

open Erdos556

def anchorSlot {t : Nat} (i : Fin (4*t)) : Fin (2*t) :=
  ⟨2*(i.val/4)+(if i.val%4=0 then 0 else 1),by split <;> omega⟩

def vertex {N t : Nat} (X D : Fin t → Fin N) (A : Fin (2*t) → Fin N)
    (i : Fin (4*t)) : Fin N :=
  if x : i.val%4=1 then X ⟨i.val/4,by omega⟩
  else if d : i.val%4=3 then D ⟨i.val/4,by omega⟩
  else A (anchorSlot i)

theorem injective {N t : Nat} (X D : Fin t → Fin N) (A : Fin (2*t) → Fin N)
    (xi : Function.Injective X) (di : Function.Injective D) (ai : Function.Injective A)
    (xd : ∀ i j,X i ≠ D j) (xa : ∀ i j,X i ≠ A j) (da : ∀ i j,D i ≠ A j) :
    Function.Injective (vertex X D A) := by
  intro i j same
  by_cases ix : i.val%4=1
  · by_cases jx : j.val%4=1
    · simp only [vertex,ix,jx,dite_eq_left,dite_eq_right] at same
      have equal : i.val/4=j.val/4 := congrArg (fun k : Fin t => k.val) (xi same)
      exact Fin.ext (by omega)
    · by_cases jd : j.val%4=3
      · simp only [vertex,ix,jx,jd,dite_eq_left,dite_eq_right] at same
        exact False.elim (xd _ _ same)
      · simp only [vertex,ix,jx,jd,dite_eq_left,dite_eq_right] at same
        exact False.elim (xa _ _ same)
  · by_cases id : i.val%4=3
    · by_cases jx : j.val%4=1
      · simp only [vertex,ix,id,jx,dite_eq_left,dite_eq_right] at same
        exact False.elim (xd _ _ same.symm)
      · by_cases jd : j.val%4=3
        · simp only [vertex,ix,id,jx,jd,dite_eq_left,dite_eq_right] at same
          have equal : i.val/4=j.val/4 := congrArg (fun k : Fin t => k.val) (di same)
          exact Fin.ext (by omega)
        · simp only [vertex,ix,id,jx,jd,dite_eq_left,dite_eq_right] at same
          exact False.elim (da _ _ same)
    · by_cases jx : j.val%4=1
      · simp only [vertex,ix,id,jx,dite_eq_left,dite_eq_right] at same
        exact False.elim (xa _ _ same.symm)
      · by_cases jd : j.val%4=3
        · simp only [vertex,ix,id,jx,jd,dite_eq_left,dite_eq_right] at same
          exact False.elim (da _ _ same.symm)
        · simp only [vertex,ix,id,jx,jd,dite_eq_left,dite_eq_right] at same
          have equal : 2*(i.val/4)+(if i.val%4=0 then 0 else 1)=
              2*(j.val/4)+(if j.val%4=0 then 0 else 1) :=
              congrArg (fun k : Fin (2*t) => k.val) (ai same)
          split at equal <;> split at equal <;> exact Fin.ext (by omega)

theorem form_path {N t : Nat} (X D : Fin t → Fin N) (A : Fin (2*t) → Fin N)
    (xi : Function.Injective X) (di : Function.Injective D) (ai : Function.Injective A)
    (xd : ∀ i j,X i ≠ D j) (xa : ∀ i j,X i ≠ A j) (da : ∀ i j,D i ≠ A j)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (cut : ∀ i j,colour (D i) (A j)=c)
    (attachments : ∀ i,colour (X ⟨i.val/2,by omega⟩) (A i)=c) :
    ∃ path : OddWindows.Path (fun x y => colour x y=c) (4*t),
      ∀ i,path.vertex i=vertex X D A i := by
  refine ⟨⟨vertex X D A,injective X D A xi di ai xd xa da,?_⟩,fun _ => rfl⟩
  intro i
  change colour (vertex X D A ⟨i.val,by omega⟩) (vertex X D A ⟨i.val+1,by omega⟩)=c
  by_cases phase0 : i.val%4=0
  · have next : (i.val+1)%4=1 := by omega
    have half : (i.val+1)/4=i.val/4 := by omega
    have witness : (2*(i.val/4))/2=i.val/4 := by omega
    have edge := (symmetric _ _).trans (attachments ⟨2*(i.val/4),by omega⟩)
    simpa [vertex,anchorSlot,phase0,next,half,witness] using edge
  by_cases phase1 : i.val%4=1
  · have next : (i.val+1)%4=2 := by omega
    have half : (i.val+1)/4=i.val/4 := by omega
    have witness : (2*(i.val/4)+1)/2=i.val/4 := by omega
    have edge := attachments ⟨2*(i.val/4)+1,by omega⟩
    simpa [vertex,anchorSlot,phase1,next,half,witness] using edge
  by_cases phase2 : i.val%4=2
  · have next : (i.val+1)%4=3 := by omega
    simpa [vertex,anchorSlot,phase2,next] using
      (symmetric _ _).trans (cut ⟨(i.val+1)/4,by omega⟩ ⟨2*(i.val/4)+1,by omega⟩)
  · have phase3 : i.val%4=3 := by omega
    have next : (i.val+1)%4=0 := by omega
    simpa [vertex,anchorSlot,phase3,next] using
      cut ⟨i.val/4,by omega⟩ ⟨2*((i.val+1)/4),by omega⟩

theorem ends {N t : Nat} (positive : 0 < t)
    (X D : Fin t → Fin N) (A : Fin (2*t) → Fin N) :
    vertex X D A ⟨0,by omega⟩=A ⟨0,by omega⟩ ∧
      vertex X D A ⟨4*t-1,by omega⟩=D ⟨t-1,by omega⟩ := by
  constructor
  · simp [vertex,anchorSlot]
  · have phase : (4*t-1)%4=3 := by omega
    have slot : (4*t-1)/4=t-1 := by omega
    simp [vertex,phase,slot]

#check injective
#print axioms injective
#check form_path
#print axioms form_path
#check ends
#print axioms ends

end Erdos556External.RedReservoirBlocks
