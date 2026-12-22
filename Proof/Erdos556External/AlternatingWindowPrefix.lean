module
import all Erdos556External.AlternatingWindowExtensions

/-! Private #556, Christian Hissibini. Necessary constructors for KR4.3:
delete the last anchor by taking a genuine prefix, then append actual
new anchors. These supports are not independent progress units.
Candidate, not admitted.
-/
namespace Erdos556External.AlternatingCycleWindow
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

theorem Window.offset_le_twice_index {N L m : Nat} {H : Graph N} {cycle : Fin L → Fin N}
    {E : List (Fin N)} (W : Window H cycle E m) (i : Fin W.anchors) : W.offset i≤2*i.val := by
  have all : ∀ j,(small : j<W.anchors) → W.offset ⟨j,small⟩≤2*j := by
    intro j
    induction j with
    | zero =>
      intro small
      rw [W.first_zero]
      exact Nat.zero_le _
    | succ j induction =>
      intro small
      have previous := induction (by omega)
      have next := W.step ⟨j,by omega⟩
      change W.offset ⟨j+1,small⟩=W.offset ⟨j,by omega⟩+1 ∨
        W.offset ⟨j+1,small⟩=W.offset ⟨j,by omega⟩+2 at next
      rcases next with one | two <;> omega
  exact all i.val i.isLt

theorem Window.last_offset_bounds {N L m : Nat} {H : Graph N} {cycle : Fin L → Fin N}
    {E : List (Fin N)} (W : Window H cycle E m) (four : 4≤L) :
    W.lastOffset+4≤L ∧ W.lastOffset+2≤2*W.anchors := by
  have span := W.span W.lastIndex
  have rank := W.offset_le_twice_index W.lastIndex
  have positive := W.positive
  change W.lastOffset≤L-4 at span
  change W.lastOffset≤2*(W.anchors-1) at rank
  omega

noncomputable def Window.takePrefix {N L m : Nat} {H : Graph N} {cycle : Fin L → Fin N}
    {E : List (Fin N)} (W : Window H cycle E m) (d : Nat) (positive : 1≤d) (small : d≤W.anchors) :
    Window H cycle E m := by
  let outer : Fin (d+1) → Fin N := fun i => W.outer ⟨i.val,by have := i.isLt;omega⟩
  let offset : Fin d → Nat := fun i => W.offset ⟨i.val,by have := i.isLt;omega⟩
  refine {
    anchors := d
    positive := positive
    bounded := by have := W.bounded;omega
    outer := outer
    outer_injective := ?_
    outer_mem := fun i => W.outer_mem _
    base := W.base
    offset := offset
    first_zero := W.first_zero
    strict := fun i j less => W.strict _ _ less
    step := ?_
    span := fun i => W.span _
    left_edge := by intro i;exact W.left_edge ⟨i.val,by have := i.isLt;omega⟩
    right_edge := by intro i;exact W.right_edge ⟨i.val,by have := i.isLt;omega⟩ }
  · intro i j equal
    exact Fin.ext (congrArg (fun k : Fin (W.anchors+1) => k.val) (W.outer_injective equal))
  · intro i
    exact W.step ⟨i.val,by have := i.isLt;omega⟩

theorem Window.append_avoids {N L m : Nat} {H : Graph N} {cycle : Fin L → Fin N}
    {E : List (Fin N)} (W : Window H cycle E m) (slack : W.anchors+1<m)
    (gap : Nat) (gapSize : gap=1 ∨ gap=2) (room : W.lastOffset+gap+4≤L)
    (fresh : Fin N) (freshIn : fresh∈E) (freshAvoid : ∀ i,fresh≠W.outer i)
    (left : H.Adj (W.outer (Fin.last W.anchors)) (cycle (cycleStep W.base (W.lastOffset+gap))))
    (right : H.Adj (cycle (cycleStep W.base (W.lastOffset+gap))) fresh)
    (other : Fin N) (oldAvoid : ∀ i,other≠W.outer i) (different : other≠fresh) :
    ∀ i,other≠(W.append slack gap gapSize room fresh freshIn freshAvoid left right).outer i := by
  change ∀ i : Fin (W.anchors+1+1),other≠Fin.lastCases fresh W.outer i
  intro i
  induction i using Fin.lastCases with
  | last => simpa only [Fin.lastCases_last] using different
  | cast i => simpa only [Fin.lastCases_castSucc] using oldAvoid i

noncomputable def two_anchor_window {N L m : Nat} (three : 3≤m)
    (H : Graph N) (cycle : Fin L → Fin N) (E : List (Fin N))
    (outer : Fin 3 → Fin N) (distinct : Function.Injective outer) (inside : ∀ i,outer i∈E)
    (base : Fin L) (gap : Nat) (gapSize : gap=1 ∨ gap=2) (room : gap+4≤L)
    (firstLeft : H.Adj (outer 0) (cycle (cycleStep base 0)))
    (firstRight : H.Adj (cycle (cycleStep base 0)) (outer 1))
    (secondLeft : H.Adj (outer 1) (cycle (cycleStep base gap)))
    (secondRight : H.Adj (cycle (cycleStep base gap)) (outer 2)) : Window H cycle E m := by
  let offset := fun i : Fin 2 => if i.val=0 then 0 else gap
  have positive : 1≤gap := by rcases gapSize with first | second <;> omega
  refine {
    anchors := 2
    positive := by omega
    bounded := three
    outer := outer
    outer_injective := distinct
    outer_mem := inside
    base := base
    offset := offset
    first_zero := rfl
    strict := ?_
    step := ?_
    span := ?_
    left_edge := ?_
    right_edge := ?_ }
  · intro i j less
    have first : i.val=0 := by have := j.isLt;omega
    have second : j.val=1 := by have := j.isLt;omega
    change (if i.val=0 then 0 else gap)<(if j.val=0 then 0 else gap)
    rw [ite_eq_left first,ite_eq_right (show ¬j.val=0 by omega)]
    omega
  · intro i
    have zero : i.val=0 := by have := i.isLt;omega
    simpa only [offset,zero,ite_eq_left rfl,ite_eq_right (by decide : ¬(0+1 : Nat)=0),Nat.zero_add] using gapSize
  · intro i
    change (if i.val=0 then 0 else gap)≤L-4
    split <;> omega
  · intro i
    by_cases first : i.val=0
    · have index : i=0 := Fin.ext first
      subst i
      exact firstLeft
    · have index : i=1 := Fin.ext (show i.val=1 by have := i.isLt;omega)
      subst i
      exact secondLeft
  · intro i
    by_cases first : i.val=0
    · have index : i=0 := Fin.ext first
      subst i
      exact firstRight
    · have index : i=1 := Fin.ext (show i.val=1 by have := i.isLt;omega)
      subst i
      exact secondRight

theorem Window.append_last_offset {N L m : Nat} {H : Graph N} {cycle : Fin L → Fin N}
    {E : List (Fin N)} (W : Window H cycle E m) (slack : W.anchors+1<m)
    (gap : Nat) (gapSize : gap=1 ∨ gap=2) (room : W.lastOffset+gap+4≤L)
    (fresh : Fin N) (freshIn : fresh∈E) (freshAvoid : ∀ i,fresh≠W.outer i)
    (left : H.Adj (W.outer (Fin.last W.anchors)) (cycle (cycleStep W.base (W.lastOffset+gap))))
    (right : H.Adj (cycle (cycleStep W.base (W.lastOffset+gap))) fresh) :
    (W.append slack gap gapSize room fresh freshIn freshAvoid left right).lastOffset=W.lastOffset+gap := by
  change Fin.lastCases (W.lastOffset+gap) W.offset
    (⟨W.anchors+1-1,by omega⟩ : Fin (W.anchors+1))=W.lastOffset+gap
  have index : (⟨W.anchors+1-1,by omega⟩ : Fin (W.anchors+1))=Fin.last W.anchors :=
    Fin.ext (show W.anchors+1-1=W.anchors by omega)
  rw [index,Fin.lastCases_last]

theorem Window.replaceLast_avoids {N L m : Nat} {H : Graph N} {cycle : Fin L → Fin N}
    {E : List (Fin N)} (W : Window H cycle E m)
    (fresh : Fin N) (freshIn : fresh∈E) (freshAvoid : ∀ i,fresh≠W.outer i)
    (edge : H.Adj (cycle (cycleStep W.base W.lastOffset)) fresh)
    (other : Fin N) (oldAvoid : ∀ i,other≠W.outer i) (different : other≠fresh) :
    ∀ i,other≠(W.replaceLast fresh freshIn freshAvoid edge).outer i := by
  change ∀ i : Fin (W.anchors+1),other≠Fin.lastCases fresh (fun k : Fin W.anchors => W.outer k.castSucc) i
  intro i
  induction i using Fin.lastCases with
  | last => simpa only [Fin.lastCases_last] using different
  | cast i => simpa only [Fin.lastCases_castSucc] using oldAvoid i.castSucc

theorem Window.replaceLast_frees_old_end {N L m : Nat} {H : Graph N} {cycle : Fin L → Fin N}
    {E : List (Fin N)} (W : Window H cycle E m)
    (fresh : Fin N) (freshIn : fresh∈E) (freshAvoid : ∀ i,fresh≠W.outer i)
    (edge : H.Adj (cycle (cycleStep W.base W.lastOffset)) fresh) :
    ∀ i,W.outer (Fin.last W.anchors)≠(W.replaceLast fresh freshIn freshAvoid edge).outer i := by
  change ∀ i : Fin (W.anchors+1),W.outer (Fin.last W.anchors)≠Fin.lastCases fresh (fun k : Fin W.anchors => W.outer k.castSucc) i
  intro i
  induction i using Fin.lastCases with
  | last => simpa only [Fin.lastCases_last] using Ne.symm (freshAvoid (Fin.last W.anchors))
  | cast i =>
    rw [Fin.lastCases_castSucc]
    intro equal
    have indices := W.outer_injective equal
    have values := congrArg (fun j : Fin (W.anchors+1) => j.val) indices
    change W.anchors=i.val at values
    have bound := i.isLt
    omega

#check Window.takePrefix
#check two_anchor_window
end Erdos556External.AlternatingCycleWindow
