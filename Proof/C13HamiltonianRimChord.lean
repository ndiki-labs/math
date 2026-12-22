module
import all C13PathsOnDisjointSets

/-! Christian Hissibini, private. A same-part chord of an alternating
rim is consumed by the two edges from an outside vertex to the
predecessors of its endpoints. -/
namespace Erdos556External.C13HamiltonianRimChord

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep cycleStep_add cycleRotation_injective)
open ExteriorBlockReduction
set_option autoImplicit false

theorem closes {n m : Nat} (G : Graph n) (R : Rim G m)
    (size : 3≤m) (x y : Fin m) (distinct : x≠y)
    (chord : (relation G).Adj (R.vertices x) (R.vertices y))
    (z : Fin n) (fresh : z∉Set.range R.vertices)
    (first : (relation G).Adj z (R.vertices (cycleStep x (m-1))))
    (second : (relation G).Adj z (R.vertices (cycleStep y (m-1)))) :
    G.ContainsCycle (m+1) := by
  let p (j : Fin m) := cycleStep x j.val
  have perm : Function.Bijective p := Finite.injective_iff_bijective.mp (cycleRotation_injective x)
  obtain ⟨d,atEnd⟩ := perm.2 y
  have atStart : p ⟨0,by omega⟩=x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  have positive : 0<d.val := by
    by_contra! zero
    have eq : d=⟨0,by omega⟩ := Fin.ext (by change d.val=0;omega)
    exact distinct (atStart.symm.trans (eq ▸ atEnd))
  have rStep (j : Fin m) : (relation G).Adj (R.vertices (p j))
      (R.vertices (p (cycleStep j 1))) := by
    have rotate : p (cycleStep j 1)=cycleStep (p j) 1 := by
      apply Fin.ext
      change (x.val+(j.val+1)%m)%m=((x.val+j.val)%m+1)%m
      rw [Nat.add_mod_mod,Nat.mod_add_mod,Nat.add_assoc]
    rw [rotate]
    exact R.follows _ _ rfl
  have before (j : Fin m) (pos : 0<j.val) :
      p ⟨j.val-1,by omega⟩=cycleStep (p j) (m-1) := by
    change cycleStep x (j.val-1)=cycleStep (cycleStep x j.val) (m-1)
    rw [cycleStep_add]
    apply Fin.ext
    change (x.val+(j.val-1))%m=(x.val+(j.val+(m-1)))%m
    rw [show x.val+(j.val+(m-1))=(x.val+(j.val-1))+m by omega,Nat.add_mod_right]
  let base (j : Fin m) := R.vertices (p j)
  let middle := m-d.val+1
  let label (i : Fin (m+1)) : Fin n :=
    if zero : i.val=0 then base ⟨0,by omega⟩
    else if early : i.val<middle then base ⟨d.val+i.val-1,by dsimp [middle] at early;omega⟩
    else if same : i.val=middle then z
    else base ⟨m-i.val+1,by dsimp [middle] at same early;omega⟩
  have midRoom : middle≤m := by dsimp [middle];omega
  have fromRim (i : Fin (m+1)) (off : i.val≠middle) : ∃ j : Fin m,label i=base j := by
    unfold label
    split
    · exact ⟨_,rfl⟩
    split
    · exact ⟨_,rfl⟩
    exact ⟨_,rfl⟩
  have fromBase : Function.Injective base := R.vertices.injective.comp perm.1
  have apart (j : Fin m) : base j≠z := fun eq=>fresh ⟨p j,eq⟩
  have once : Function.Injective label := by
    intro i j eq
    by_cases hi : i.val=middle <;> by_cases hj : j.val=middle
    · exact Fin.ext (hi.trans hj.symm)
    · have zi : label i=z := by dsimp only [label];rw [dite_eq_right (show i.val≠0 by dsimp [middle] at hi;omega),
          dite_eq_right (show ¬i.val<middle by omega),dite_eq_left hi]
      obtain ⟨b,bb⟩ := fromRim j hj
      exact (apart b (bb.symm.trans (eq.symm.trans zi))).elim
    · have zj : label j=z := by dsimp only [label];rw [dite_eq_right (show j.val≠0 by dsimp [middle] at hj;omega),
          dite_eq_right (show ¬j.val<middle by omega),dite_eq_left hj]
      obtain ⟨b,bb⟩ := fromRim i hi
      exact (apart b (bb.symm.trans (eq.trans zj))).elim
    apply Fin.ext
    dsimp only [label] at eq
    split_ifs at eq with zeroI earlyI eqI zeroJ earlyJ eqJ <;>
      first | contradiction | have value := congrArg (fun t : Fin m=>t.val) (fromBase eq); dsimp [middle] at *; omega
  have zeroLabel : label ⟨0,by omega⟩=R.vertices x := by
    have value : label ⟨0,by omega⟩=base ⟨0,by omega⟩ := by simp [label]
    exact value.trans (congrArg R.vertices atStart)
  have endLabel : label ⟨1,by omega⟩=R.vertices y := by
    have lm : 1<middle := by dsimp [middle];omega
    have value : label ⟨1,by omega⟩=base d := by
      dsimp only [label]
      rw [dite_eq_right (by decide : 1≠0),dite_eq_left lm]
      exact congrArg base (Fin.ext (by change d.val+1-1=d.val;omega))
    exact value.trans (congrArg R.vertices atEnd)
  have middleLabel (i : Fin (m+1)) (h : i.val=middle) : label i=z := by
    dsimp only [label]
    rw [dite_eq_right (show i.val≠0 by dsimp [middle] at h;omega),
      dite_eq_right (show ¬i.val<middle by omega),dite_eq_left h]
  have earlyLabel (i : Fin (m+1)) (pos : 0<i.val) (h : i.val<middle) :
      label i=base ⟨d.val+i.val-1,by dsimp [middle] at h;omega⟩ := by
    dsimp only [label]
    rw [dite_eq_right (by omega : i.val≠0),dite_eq_left h]
  have lateLabel (i : Fin (m+1)) (h : middle<i.val) :
      label i=base ⟨m-i.val+1,by dsimp [middle] at h;omega⟩ := by
    dsimp only [label]
    rw [dite_eq_right (show i.val≠0 by dsimp [middle] at h;omega),
      dite_eq_right (by omega : ¬i.val<middle),dite_eq_right (by omega : i.val≠middle)]
  refine (C12RimSplice.exact_iff G).mp ⟨label,once,?_⟩
  intro i
  let j := cycleStep i 1
  by_cases wrap : i.val=m
  · have wrapsToZero : j=⟨0,by omega⟩ := Fin.ext (by change (i.val+1)%(m+1)=0;rw [wrap,Nat.mod_self])
    change (relation G).Adj (label i) (label j)
    rw [wrapsToZero,zeroLabel]
    by_cases only : d.val=1
    · have mid : i.val=middle := by dsimp [middle];omega
      rw [middleLabel i mid]
      have predY : cycleStep y (m-1)=x := by
        have old := before d positive
        rw [atEnd] at old
        have index : (⟨d.val-1,by omega⟩ : Fin m)=⟨0,by omega⟩ := Fin.ext (by change d.val-1=0;omega)
        rw [index,atStart] at old
        exact old.symm
      exact predY ▸ second
    have late : middle<i.val := by dsimp [middle];omega
    rw [lateLabel i late]
    have norm : (⟨m-i.val+1,by dsimp [middle] at late;omega⟩ : Fin m)=⟨1,by omega⟩ := Fin.ext (by change m-i.val+1=1;omega)
    rw [norm]
    have baseZero : base ⟨0,by omega⟩=R.vertices x := congrArg R.vertices atStart
    rw [←baseZero]
    have nextZero : cycleStep (⟨0,by omega⟩ : Fin m) 1=⟨1,by omega⟩ :=
      Fin.ext (by change 1%m=1;exact Nat.mod_eq_of_lt (by omega))
    have link := rStep ⟨0,by omega⟩
    rw [nextZero] at link
    exact (relation G).symmetric link
  have jump : j.val=i.val+1 := Nat.mod_eq_of_lt (by omega)
  change (relation G).Adj (label i) (label j)
  by_cases initial : i.val=0
  · rw [show i=⟨0,by omega⟩ from Fin.ext initial,zeroLabel,
        show j=⟨1,by omega⟩ from Fin.ext (by change j.val=1;omega),endLabel]
    exact chord
  by_cases early : j.val<middle
  · have prev : i.val<middle := by omega
    rw [earlyLabel i (by omega) prev,earlyLabel j (by omega) early]
    let k : Fin m := ⟨d.val+i.val-1,by dsimp [middle] at prev;omega⟩
    have advance : cycleStep k 1=(⟨d.val+j.val-1,by dsimp [middle] at early;omega⟩ : Fin m) := by
      apply Fin.ext
      change (k.val+1)%m=d.val+j.val-1
      rw [Nat.mod_eq_of_lt (by dsimp [k,middle] at *;omega)]
      dsimp [k]
      omega
    exact advance ▸ rStep k
  by_cases arrive : j.val=middle
  · have prev : i.val<middle := by omega
    rw [earlyLabel i (by omega) prev,middleLabel j arrive]
    have index : (⟨d.val+i.val-1,by dsimp [middle] at prev;omega⟩ : Fin m)=
        ⟨m-1,by omega⟩ := Fin.ext (by change d.val+i.val-1=m-1;dsimp [middle] at arrive;omega)
    rw [index]
    exact (relation G).symmetric first
  by_cases leave : i.val=middle
  · have after : middle<j.val := by omega
    rw [middleLabel i leave,lateLabel j after]
    have index : (⟨m-j.val+1,by dsimp [middle] at after;omega⟩ : Fin m)=
        ⟨d.val-1,by omega⟩ := Fin.ext (by change m-j.val+1=d.val-1;dsimp [middle] at leave;omega)
    rw [index]
    have after := before d positive
    rw [atEnd] at after
    change (relation G).Adj z (R.vertices (p ⟨d.val-1,by omega⟩))
    rw [after]
    exact second
  have prev : middle<i.val := by omega
  have after : middle<j.val := by omega
  rw [lateLabel i prev,lateLabel j after]
  let k : Fin m := ⟨m-j.val+1,by dsimp [middle] at after;omega⟩
  have advance : cycleStep k 1=(⟨m-i.val+1,by dsimp [middle] at prev;omega⟩ : Fin m) := by
    apply Fin.ext
    change (k.val+1)%m=m-i.val+1
    rw [Nat.mod_eq_of_lt (by dsimp [k,middle] at *;omega)]
    dsimp [k]
    omega
  exact (relation G).symmetric (advance ▸ rStep k)

#print axioms closes
end Erdos556External.C13HamiltonianRimChord
