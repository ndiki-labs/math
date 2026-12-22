module
import all Erdos556External.Even47DetourIncidence

namespace Erdos556External.Odd39FanPathLift

open SimpleGraph Erdos556.OddWindows TwoPathExtension
open ThreeSegmentFan (Exterior)
set_option autoImplicit false
universe u

def label {V : Type u} {p e : Nat} {G : SimpleGraph V} {P : Path G.Adj (p+1)}
    {Q : Path G.Adj 7} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (extra : Fin e→Exterior P Q apart) : Fin (7+e) → V :=
  Fin.append Q.vertex (fun j=>(extra j).val.val)

theorem core_label {V : Type u} {p e : Nat} {G : SimpleGraph V} {P : Path G.Adj (p+1)}
    {Q : Path G.Adj 7} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (extra : Fin e→Exterior P Q apart) (i : Fin (7+e)) (h : i.val<7) :
    label extra i=Q.vertex ⟨i.val,h⟩ := by
  have eq : Fin.castAdd e (⟨i.val,h⟩ : Fin 7)=i := Fin.ext rfl
  calc
    label extra i=label extra (Fin.castAdd e ⟨i.val,h⟩) := congrArg (label extra) eq.symm
    _=Q.vertex ⟨i.val,h⟩ := Fin.append_left _ _ _

theorem extra_label {V : Type u} {p e : Nat} {G : SimpleGraph V} {P : Path G.Adj (p+1)}
    {Q : Path G.Adj 7} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (extra : Fin e→Exterior P Q apart) (i : Fin e) :
    label extra (Fin.natAdd 7 i)=(extra i).val.val := Fin.append_right _ _ i

theorem consecutive {V : Type u} {p e : Nat} {G : SimpleGraph V} {P : Path G.Adj (p+1)}
    {Q : Path G.Adj 7} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (extra : Fin e→Exterior P Q apart) {i j : Fin (7+e)}
    (within : i.val<6) (next : j.val=i.val+1) : G.Adj (label extra i) (label extra j) := by
  rw [core_label extra i (by omega),core_label extra j (by omega)]
  let k : Fin 6 := ⟨i.val,within⟩
  have left : k.castSucc=(⟨i.val,by omega⟩ : Fin 7) := Fin.ext rfl
  have right : k.succ=(⟨j.val,by omega⟩ : Fin 7) := Fin.ext next.symm
  rw [←left,←right]
  exact Q.step k

theorem label_inj {V : Type u} {p e : Nat} {G : SimpleGraph V} {P : Path G.Adj (p+1)}
    {Q : Path G.Adj 7} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (extra : Fin e→Exterior P Q apart) (inj : Function.Injective extra) :
    Function.Injective (label extra) := by
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro a j
    refine Fin.addCases ?_ ?_ j
    · intro b h
      simp only [label,Fin.append_left] at h
      exact congrArg (Fin.castAdd e) (Q.injective h)
    intro b h
    simp only [label,Fin.append_left,Fin.append_right] at h
    exact ((extra b).property a (Subtype.ext h)).elim
  intro a j
  refine Fin.addCases ?_ ?_ j
  · intro b h
    simp only [label,Fin.append_left,Fin.append_right] at h
    exact ((extra a).property b (Subtype.ext h.symm)).elim
  intro b h
  simp only [label,Fin.append_right] at h
  exact congrArg (Fin.natAdd 7) (inj (Subtype.ext (Subtype.ext h)))

theorem lift {V : Type u} {p e d : Nat} {G : SimpleGraph V} {P : Path G.Adj (p+1)}
    {Q : Path G.Adj 7} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (extra : Fin e→Exterior P Q apart) (inj : Function.Injective extra)
    (f : Fin (6+d+1)→Fin (7+e)) (once : Function.Injective f) (one : 1≤d) (two : d≤2)
    (first : f 0=0) (last : f ⟨6+d,by omega⟩=6)
    (chain : ∀ i : Fin (6+d),G.Adj (label extra (f i.castSucc)) (label extra (f i.succ))) :
    OutsideExtension P Q := by
  let R : Path G.Adj (6+d+1) := ⟨label extra∘f,(label_inj extra inj).comp once,chain⟩
  refine ⟨d,one,two,R,?_,?_,?_⟩
  · change label extra (f 0)=Q.vertex 0
    rw [first]
    exact core_label extra 0 (by simp)
  · change label extra (f ⟨6+d,by omega⟩)=Q.vertex 6
    rw [last]
    have room : 6<7+e := by omega
    have val : (6 : Fin (7+e)).val=6 := Nat.mod_eq_of_lt room
    have proof : (6 : Fin (7+e)).val<7 := by rw [val];decide
    have index : (⟨(6 : Fin (7+e)).val,proof⟩ : Fin 7)=6 := Fin.ext val
    exact (core_label extra 6 proof).trans (congrArg Q.vertex index)
  intro i j
  change P.vertex i≠label extra (f j)
  refine Fin.addCases ?_ ?_ (f j)
  · intro a
    rw [label,Fin.append_left]
    exact apart i a
  intro a
  rw [extra_label]
  exact (extra a).val.property i

#print axioms lift
end Erdos556External.Odd39FanPathLift
