module
import all Erdos556External.AlternatingEndpointForcing
import all Erdos556External.AlternatingWindowPrefix

/-! Private #556, Christian Hissibini. Candidate KR4.3 span consumer.
Actual prefix deletion and additions, including the one-anchor case.
Not admitted; do not infer a closure or Ramsey result from this file.
-/
namespace Erdos556External.AlternatingCycleWindow
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

private theorem orient_cover {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y) :
    ∀ x y,x≠y → (if P.red_first then G else H).Adj x y ∨ (if P.red_first then H else G).Adj x y := by
  intro x y different
  rcases covers x y different with first | second
  · cases flag : P.red_first <;> simp [first]
  · cases flag : P.red_first <;> simp [second]

private theorem red_max {N m : Nat} {G H : Graph N} (P : Prepared G H m) :
    ¬(if P.red_first then G else H).HasCycleAtLeast (P.length+1) := by
  cases flag : P.red_first
  · simpa [flag] using P.max_second
  · simpa [flag] using P.max_first

private theorem blue_before {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (w : Fin N) (inside : w∈P.E) (i : Fin P.length)
    (contact : (if P.red_first then G else H).Adj w (P.cycle (cycleStep i 1))) :
    (if P.red_first then H else G).Adj w (P.cycle i) := by
  let R := if P.red_first then G else H
  rcases orient_cover P covers w (P.cycle i) (P.outside w inside i) with red | blue
  · let first := Graph.SimplePath.one (R.symmetric red)
    have fresh : ∀ j,first.vertex j≠P.cycle (cycleStep i 1) := by
      intro j equal
      change (if j.val=0 then P.cycle i else w)=P.cycle (cycleStep i 1) at equal
      split at equal
      · exact Erdos556.next_ne (by have := P.four;omega) i (P.cycle_injective equal)
      · exact P.outside w inside _ equal
    let path := first.snoc (P.cycle (cycleStep i 1)) fresh contact
    have interior : ∀ j,0<j.val → j.val<2 → ∀ t,path.vertex j≠P.cycle t := by
      intro j positive before t
      have location : j=(⟨1,by decide⟩ : Fin 2).castSucc := Fin.ext (show j.val=1 by omega)
      rw [location]
      simpa only [path,Graph.SimplePath.snoc,Fin.lastCases_castSucc,first,Graph.SimplePath.one,
        ite_eq_right (show ¬(1 : Nat)=0 by decide)] using P.outside w inside t
    have impossible := R.longestCycle_ear_bound P.cycle P.cycle_injective P.red_rim (red_max P)
      i 1 (by omega) (by have := P.four;omega) (by omega) path interior
    omega
  · exact blue

private theorem avoids_outer {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (w : Fin N) (avoid : ∀ k,w≠P.path.vertex k) : ∀ i,w≠P.window.outer i := by
  intro i equal
  let k : Fin (2*P.window.anchors+1) := ⟨2*i.val,by have := i.isLt;omega⟩
  have atOuter : P.path.vertex k=P.window.outer i := by
    rw [P.path_order]
    split
    · apply congrArg P.window.outer
      apply Fin.ext
      change (2*i.val)/2=i.val
      omega
    · rename_i odd
      change ¬(2*i.val)%2=0 at odd
      omega
  exact avoid k (equal.trans atOuter.symm)

private theorem single_anchor_impossible {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (one : P.window.anchors=1) (slack : P.window.anchors+1<m)
    (room : P.window.lastOffset+6≤P.length)
    (fresh : Fin 2 → Fin N) (distinct : Function.Injective fresh) (inE : ∀ i,fresh i∈P.E)
    (avoid : ∀ i k,fresh i≠P.path.vertex k)
    (contacts : ∀ i,(if P.red_first then G else H).Adj (fresh i)
        (P.cycle (cycleStep P.window.base P.window.lastOffset)) ∧
      (if P.red_first then G else H).Adj (fresh i)
        (P.cycle (cycleStep P.window.base (P.window.lastOffset+2))))
    (back : (if P.red_first then H else G).Adj (P.window.outer P.window.lastIndex.castSucc)
      (P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (P.length-1)))) : False := by
  let B := if P.red_first then H else G
  let W := P.window
  have oneW : W.anchors=1 := one
  let base := cycleStep W.base W.lastOffset
  let pred := cycleStep base (P.length-1)
  have six : 6≤P.length := by omega
  have turn : cycleStep pred 1=base := by
    rw [cycleStep_add,show P.length-1+1=P.length by omega,cycleStep_period]
  have turnTwo : cycleStep pred 2=cycleStep W.base (W.lastOffset+1) := by
    calc
      cycleStep pred 2=cycleStep (cycleStep pred 1) 1 := (cycleStep_add pred 1 1).symm
      _=cycleStep base 1 := by rw [turn]
      _=cycleStep W.base (W.lastOffset+1) := cycleStep_add _ _ _
  have firstBlue : ∀ i,B.Adj (fresh i) (P.cycle pred) := by
    intro i
    apply blue_before P covers (fresh i) (inE i) pred
    rw [turn]
    exact (contacts i).1
  have secondBlue : ∀ i,B.Adj (fresh i) (P.cycle (cycleStep W.base (W.lastOffset+1))) := by
    intro i
    apply blue_before P covers (fresh i) (inE i) _
    simpa only [cycleStep_add,show W.lastOffset+1+1=W.lastOffset+2 by omega] using (contacts i).2
  have oldIndex : W.lastIndex.castSucc=(0 : Fin (W.anchors+1)) := Fin.ext (show W.anchors-1=0 by omega)
  have oldBlue : B.Adj (W.outer 0) (P.cycle pred) := by
    change B.Adj (W.outer W.lastIndex.castSucc) (P.cycle pred) at back
    rw [oldIndex] at back
    exact back
  let pair : Fin 2 → Fin N := Fin.lastCases (fresh 0) (fun _ : Fin 1 => W.outer 0)
  have singleDistinct : Function.Injective (fun _ : Fin 1 => W.outer 0) := by
    intro i j _
    exact Fin.ext (by have := i.isLt;have := j.isLt;omega)
  have freshAvoid : ∀ i j,fresh i≠W.outer j := fun i => avoids_outer P (fresh i) (avoid i)
  have pairDistinct : Function.Injective pair := injective_lastCases _ singleDistinct
    (fun _ => Ne.symm (freshAvoid 0 0))
  let outer : Fin 3 → Fin N := Fin.lastCases (fresh 1) pair
  have otherAvoid : ∀ i,pair i≠fresh 1 := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      simpa only [pair,Fin.lastCases_last] using
        (show fresh 0≠fresh 1 from fun equal => (by decide : (0 : Fin 2)≠1) (distinct equal))
    | cast i => simpa only [pair,Fin.lastCases_castSucc] using Ne.symm (freshAvoid 1 0)
  have outerDistinct : Function.Injective outer := injective_lastCases _ pairDistinct otherAvoid
  have outerIn : ∀ i,outer i∈P.E := by
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [outer,Fin.lastCases_last] using inE 1
    | cast i =>
      induction i using Fin.lastCases with
      | last => simpa only [outer,pair,Fin.lastCases_castSucc,Fin.lastCases_last] using inE 0
      | cast i => simpa only [outer,pair,Fin.lastCases_castSucc] using W.outer_mem 0
  have zero : cycleStep pred 0=pred := by
    apply Fin.ext
    change (pred.val+0)%P.length=pred.val
    rw [Nat.add_zero,Nat.mod_eq_of_lt pred.isLt]
  have outer0 : outer 0=W.outer 0 := rfl
  have outer1 : outer 1=fresh 0 := rfl
  have outer2 : outer 2=fresh 1 := rfl
  let extended := two_anchor_window (m:=m) (by omega) B P.cycle P.E outer outerDistinct outerIn pred 2
    (Or.inr rfl) (by omega)
    (by simpa only [zero,outer0] using oldBlue)
    (by simpa only [zero,outer1] using B.symmetric (firstBlue 0))
    (by simpa only [turnTwo,outer1] using secondBlue 0)
    (by simpa only [turnTwo,outer2] using B.symmetric (secondBlue 1))
  have impossible := P.maximum extended
  change 2≤W.anchors at impossible
  omega

private theorem predecessor_used {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (slack : P.window.anchors+1<m) (room : P.window.lastOffset+6≤P.length)
    (fresh : Fin 2 → Fin N) (distinct : Function.Injective fresh) (inE : ∀ i,fresh i∈P.E)
    (avoid : ∀ i k,fresh i≠P.path.vertex k)
    (contacts : ∀ i,(if P.red_first then G else H).Adj (fresh i)
        (P.cycle (cycleStep P.window.base P.window.lastOffset)) ∧
      (if P.red_first then G else H).Adj (fresh i)
        (P.cycle (cycleStep P.window.base (P.window.lastOffset+2))))
    (back : (if P.red_first then H else G).Adj (P.window.outer P.window.lastIndex.castSucc)
      (P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (P.length-1)))) :
    ∃ k,P.path.vertex k=P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (P.length-1)) := by
  by_cases one : P.window.anchors=1
  · exact False.elim (single_anchor_impossible P covers one slack room fresh distinct inE avoid contacts back)
  apply Classical.byContradiction
  intro unused
  let B := if P.red_first then H else G
  let W := P.window
  have two : 2≤W.anchors := by have := W.positive;have oneW : ¬W.anchors=1 := one;omega
  have slackW : W.anchors+1<m := slack
  have roomW : W.lastOffset+6≤P.length := room
  let S := W.takePrefix (W.anchors-1) (by omega) (by omega)
  have sizeS : S.anchors=W.anchors-1 := rfl
  let pred := cycleStep (cycleStep W.base W.lastOffset) (P.length-1)
  have offsetEq : S.lastOffset=W.offset ⟨W.anchors-2,by omega⟩ := by
    apply congrArg W.offset
    apply Fin.ext
    change (W.anchors-1)-1=W.anchors-2
    omega
  have lastIndex : (⟨W.anchors-2+1,by omega⟩ : Fin W.anchors)=W.lastIndex :=
    Fin.ext (show W.anchors-2+1=W.anchors-1 by omega)
  have steps := W.step ⟨W.anchors-2,by omega⟩
  rw [lastIndex] at steps
  change W.lastOffset=W.offset ⟨W.anchors-2,by omega⟩+1 ∨
    W.lastOffset=W.offset ⟨W.anchors-2,by omega⟩+2 at steps
  rw [←offsetEq] at steps
  have previousOnPath : ∃ k,P.path.vertex k=P.cycle (cycleStep W.base S.lastOffset) := by
    let k : Fin (2*W.anchors+1) := ⟨2*(W.anchors-2)+1,by omega⟩
    refine ⟨k,?_⟩
    rw [P.path_order]
    split
    · rename_i even
      change (2*(W.anchors-2)+1)%2=0 at even
      omega
    · rw [offsetEq]
      apply congrArg P.cycle
      apply congrArg (cycleStep W.base)
      apply congrArg W.offset
      apply Fin.ext
      change (2*(W.anchors-2)+1)/2=W.anchors-2
      omega
  have finalTwo : W.lastOffset=S.lastOffset+2 := by
    rcases steps with oneStep | twoStep
    · have atPrevious : pred=cycleStep W.base S.lastOffset := by
        change cycleStep (cycleStep W.base W.lastOffset) (P.length-1)=cycleStep W.base S.lastOffset
        rw [cycleStep_add,show W.lastOffset+(P.length-1)=S.lastOffset+P.length by omega,
          ←cycleStep_add,cycleStep_period]
      obtain ⟨k,equal⟩ := previousOnPath
      exact False.elim (unused ⟨k,equal.trans (congrArg P.cycle atPrevious.symm)⟩)
    · exact twoStep
  have endEq : S.outer (Fin.last S.anchors)=W.outer W.lastIndex.castSucc := by
    apply congrArg W.outer
    apply Fin.ext
    change W.anchors-1=W.anchors-1
    rfl
  have predEq : cycleStep S.base (S.lastOffset+1)=pred := by
    change cycleStep W.base (S.lastOffset+1)=cycleStep (cycleStep W.base W.lastOffset) (P.length-1)
    symm
    calc
      cycleStep (cycleStep W.base W.lastOffset) (P.length-1)=cycleStep W.base (W.lastOffset+(P.length-1)) := cycleStep_add _ _ _
      _=cycleStep W.base ((S.lastOffset+1)+P.length) := congrArg (cycleStep W.base) (by omega)
      _=cycleStep (cycleStep W.base (S.lastOffset+1)) P.length := (cycleStep_add _ _ _).symm
      _=cycleStep W.base (S.lastOffset+1) := cycleStep_period _
  have predNext : cycleStep pred 1=cycleStep W.base W.lastOffset := by
    rw [cycleStep_add,show P.length-1+1=P.length by omega,cycleStep_period]
  have predBlue : ∀ i,B.Adj (fresh i) (P.cycle pred) := by
    intro i
    apply blue_before P covers (fresh i) (inE i) pred
    rw [predNext]
    exact (contacts i).1
  have afterBlue : ∀ i,B.Adj (fresh i) (P.cycle (cycleStep W.base (W.lastOffset+1))) := by
    intro i
    apply blue_before P covers (fresh i) (inE i) _
    simpa only [cycleStep_add,show W.lastOffset+1+1=W.lastOffset+2 by omega] using (contacts i).2
  have oldAvoid : ∀ i j,fresh i≠S.outer j := by
    intro i j
    have bound : j.val<S.anchors+1 := j.isLt
    change j.val<W.anchors-1+1 at bound
    have targetBound : j.val<W.anchors+1 := by omega
    exact avoids_outer P (fresh i) (avoid i) ⟨j.val,targetBound⟩
  have slackS : S.anchors+1<m := by change W.anchors-1+1<m;omega
  have roomS : S.lastOffset+1+4≤P.length := by omega
  have leftS : B.Adj (S.outer (Fin.last S.anchors)) (P.cycle (cycleStep S.base (S.lastOffset+1))) := by
    rw [endEq,predEq]
    exact back
  have rightS : B.Adj (P.cycle (cycleStep S.base (S.lastOffset+1))) (fresh 0) := by
    rw [predEq]
    exact B.symmetric (predBlue 0)
  let F := S.append slackS 1 (Or.inl rfl) roomS (fresh 0) (inE 0) (oldAvoid 0) leftS rightS
  have lastF : F.lastOffset=S.lastOffset+1 := S.append_last_offset slackS 1 (Or.inl rfl) roomS
    (fresh 0) (inE 0) (oldAvoid 0) leftS rightS
  have fresh1 : ∀ i,fresh 1≠F.outer i := S.append_avoids slackS 1 (Or.inl rfl) roomS
    (fresh 0) (inE 0) (oldAvoid 0) leftS rightS (fresh 1) (oldAvoid 1)
    (fun equal => (by decide : (1 : Fin 2)≠0) (distinct equal))
  have indexF : cycleStep F.base (F.lastOffset+2)=cycleStep W.base (W.lastOffset+1) := by
    apply congrArg (cycleStep W.base)
    rw [lastF]
    omega
  have endF : F.outer (Fin.last F.anchors)=fresh 0 := by
    change Fin.lastCases (fresh 0) S.outer (Fin.last (S.anchors+1))=fresh 0
    rw [Fin.lastCases_last]
  have slackF : F.anchors+1<m := by change W.anchors-1+1+1<m;omega
  have roomF : F.lastOffset+2+4≤P.length := by rw [lastF];omega
  have leftF : B.Adj (F.outer (Fin.last F.anchors)) (P.cycle (cycleStep F.base (F.lastOffset+2))) := by
    rw [endF,indexF]
    exact afterBlue 0
  have rightF : B.Adj (P.cycle (cycleStep F.base (F.lastOffset+2))) (fresh 1) := by
    rw [indexF]
    exact B.symmetric (afterBlue 1)
  let grown := F.append slackF 2 (Or.inr rfl) roomF (fresh 1) (inE 1) fresh1 leftF rightF
  have impossible := P.maximum grown
  change W.anchors-1+1+1≤W.anchors at impossible
  omega

private theorem last_step_one_of_predecessor {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (two : 2≤P.window.anchors) (room : P.window.lastOffset+6≤P.length)
    (used : ∃ k,P.path.vertex k=P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (P.length-1))) :
    P.window.offset ⟨P.window.anchors-2,by omega⟩+1=P.window.lastOffset := by
  let W := P.window
  have twoW : 2≤W.anchors := two
  change W.offset ⟨W.anchors-2,by omega⟩+1=W.lastOffset
  have roomW : W.lastOffset+6≤P.length := room
  have lastIndex : (⟨W.anchors-2+1,by omega⟩ : Fin W.anchors)=W.lastIndex :=
    Fin.ext (show W.anchors-2+1=W.anchors-1 by omega)
  have steps := W.step ⟨W.anchors-2,by omega⟩
  rw [lastIndex] at steps
  change W.lastOffset=W.offset ⟨W.anchors-2,by omega⟩+1 ∨
    W.lastOffset=W.offset ⟨W.anchors-2,by omega⟩+2 at steps
  have positive : 1≤W.lastOffset := by rcases steps with first | second <;> omega
  have predEq : cycleStep (cycleStep W.base W.lastOffset) (P.length-1)=cycleStep W.base (W.lastOffset-1) := by
    calc
      cycleStep (cycleStep W.base W.lastOffset) (P.length-1)=cycleStep W.base (W.lastOffset+(P.length-1)) := cycleStep_add _ _ _
      _=cycleStep W.base ((W.lastOffset-1)+P.length) := congrArg (cycleStep W.base) (by omega)
      _=cycleStep (cycleStep W.base (W.lastOffset-1)) P.length := (cycleStep_add _ _ _).symm
      _=cycleStep W.base (W.lastOffset-1) := cycleStep_period _
  obtain ⟨k,onPath⟩ := used
  rw [P.path_order] at onPath
  split at onPath
  · exact False.elim (P.outside _ (W.outer_mem _) _ onPath)
  · have kBound : k.val<2*W.anchors+1 := k.isLt
    let i : Fin W.anchors := ⟨k.val/2,by omega⟩
    have same : P.cycle (cycleStep W.base (W.offset i))=P.cycle (cycleStep W.base (W.lastOffset-1)) := by
      exact onPath.trans (congrArg P.cycle predEq)
    have span := W.span i
    have rotations := cycleRotation_injective W.base
      (show cycleStep W.base (⟨W.offset i,by omega⟩ : Fin P.length).val=
        cycleStep W.base (⟨W.lastOffset-1,by omega⟩ : Fin P.length).val from P.cycle_injective same)
    have coordinates := congrArg (fun j : Fin P.length => j.val) rotations
    change W.offset i=W.lastOffset-1 at coordinates
    have notLast : i.val≠W.anchors-1 := by
      intro equal
      have index : i=W.lastIndex := Fin.ext equal
      have value : W.offset i=W.lastOffset := congrArg W.offset index
      omega
    have before : i.val≤W.anchors-2 := by have := i.isLt;omega
    have previous : i.val=W.anchors-2 := by
      by_cases less : i.val<W.anchors-2
      · have strict := W.strict i ⟨W.anchors-2,by omega⟩ less
        rcases steps with first | second <;> omega
      · omega
    have index : i=(⟨W.anchors-2,by omega⟩ : Fin W.anchors) := Fin.ext previous
    rw [index] at coordinates
    omega

private theorem blue_after {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (w : Fin N) (inside : w∈P.E) (i : Fin P.length)
    (contact : (if P.red_first then G else H).Adj w (P.cycle i)) :
    (if P.red_first then H else G).Adj w (P.cycle (cycleStep i 1)) := by
  let R := if P.red_first then G else H
  rcases orient_cover P covers w (P.cycle (cycleStep i 1)) (P.outside w inside _) with red | blue
  · let first := Graph.SimplePath.one (R.symmetric contact)
    have fresh : ∀ j,first.vertex j≠P.cycle (cycleStep i 1) := by
      intro j equal
      change (if j.val=0 then P.cycle i else w)=P.cycle (cycleStep i 1) at equal
      split at equal
      · exact Erdos556.next_ne (by have := P.four;omega) i (P.cycle_injective equal)
      · exact P.outside w inside _ equal
    let path := first.snoc (P.cycle (cycleStep i 1)) fresh red
    have interior : ∀ j,0<j.val → j.val<2 → ∀ t,path.vertex j≠P.cycle t := by
      intro j positive before t
      have location : j=(⟨1,by decide⟩ : Fin 2).castSucc := Fin.ext (show j.val=1 by omega)
      rw [location]
      simpa only [path,Graph.SimplePath.snoc,Fin.lastCases_castSucc,first,Graph.SimplePath.one,
        ite_eq_right (show ¬(1 : Nat)=0 by decide)] using P.outside w inside t
    have impossible := R.longestCycle_ear_bound P.cycle P.cycle_injective P.red_rim (red_max P)
      i 1 (by omega) (by have := P.four;omega) (by omega) path interior
    omega
  · exact blue

private theorem span_extension_impossible {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (two : 2≤P.window.anchors) (slack : P.window.anchors+1<m)
    (room : P.window.lastOffset+7≤P.length)
    (lastStep : P.window.offset ⟨P.window.anchors-2,by omega⟩+1=P.window.lastOffset)
    (fresh : Fin 2 → Fin N) (distinct : Function.Injective fresh) (inE : ∀ i,fresh i∈P.E)
    (avoid : ∀ i k,fresh i≠P.path.vertex k)
    (contacts : ∀ i,(if P.red_first then G else H).Adj (fresh i)
        (P.cycle (cycleStep P.window.base P.window.lastOffset)) ∧
      (if P.red_first then G else H).Adj (fresh i)
        (P.cycle (cycleStep P.window.base (P.window.lastOffset+2))))
    (forward : (if P.red_first then H else G).Adj (P.window.outer P.window.lastIndex.castSucc)
      (P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) 3))) : False := by
  let B := if P.red_first then H else G
  let W := P.window
  have twoW : 2≤W.anchors := two
  have slackW : W.anchors+1<m := slack
  have roomW : W.lastOffset+7≤P.length := room
  let S := W.takePrefix (W.anchors-1) (by omega) (by omega)
  have sizeS : S.anchors=W.anchors-1 := rfl
  have offsetEq : S.lastOffset=W.offset ⟨W.anchors-2,by omega⟩ := by
    apply congrArg W.offset
    apply Fin.ext
    change (W.anchors-1)-1=W.anchors-2
    omega
  have stepS : S.lastOffset+1=W.lastOffset := by rw [offsetEq];exact lastStep
  have endEq : S.outer (Fin.last S.anchors)=W.outer W.lastIndex.castSucc := by
    apply congrArg W.outer
    apply Fin.ext
    rfl
  have oldAvoid : ∀ i j,fresh i≠S.outer j := by
    intro i j
    have bound : j.val<W.anchors-1+1 := j.isLt
    have targetBound : j.val<W.anchors+1 := by omega
    exact avoids_outer P (fresh i) (avoid i) ⟨j.val,targetBound⟩
  have beforeBlue : ∀ i,B.Adj (fresh i) (P.cycle (cycleStep S.base S.lastOffset)) := by
    intro i
    apply blue_before P covers (fresh i) (inE i) _
    rw [cycleStep_add,stepS]
    exact (contacts i).1
  have middleBlue : ∀ i,B.Adj (fresh i) (P.cycle (cycleStep W.base (W.lastOffset+1))) := by
    intro i
    apply blue_before P covers (fresh i) (inE i) _
    simpa only [cycleStep_add,show W.lastOffset+1+1=W.lastOffset+2 by omega] using (contacts i).2
  have afterBlue : ∀ i,B.Adj (fresh i) (P.cycle (cycleStep W.base (W.lastOffset+3))) := by
    intro i
    have edge := blue_after P covers (fresh i) (inE i) _ (contacts i).2
    simpa only [cycleStep_add,show W.lastOffset+2+1=W.lastOffset+3 by omega] using edge
  have replaceEdge : B.Adj (P.cycle (cycleStep S.base S.lastOffset)) (fresh 0) := B.symmetric (beforeBlue 0)
  let T := S.replaceLast (fresh 0) (inE 0) (oldAvoid 0) replaceEdge
  have lastT : T.lastOffset=S.lastOffset := rfl
  have endT : T.outer (Fin.last T.anchors)=fresh 0 := by
    change Fin.lastCases (fresh 0) (fun k : Fin S.anchors => S.outer k.castSucc) (Fin.last S.anchors)=fresh 0
    rw [Fin.lastCases_last]
  have nextFresh : ∀ i,fresh 1≠T.outer i := S.replaceLast_avoids (fresh 0) (inE 0) (oldAvoid 0)
    replaceEdge (fresh 1) (oldAvoid 1)
    (fun equal => (by decide : (1 : Fin 2)≠0) (distinct equal))
  have slackT : T.anchors+1<m := by change W.anchors-1+1<m;omega
  have roomT : T.lastOffset+2+4≤P.length := by rw [lastT];omega
  have indexT : cycleStep T.base (T.lastOffset+2)=cycleStep W.base (W.lastOffset+1) := by
    apply congrArg (cycleStep W.base)
    rw [lastT]
    omega
  have leftT : B.Adj (T.outer (Fin.last T.anchors)) (P.cycle (cycleStep T.base (T.lastOffset+2))) := by
    rw [endT,indexT]
    exact middleBlue 0
  have rightT : B.Adj (P.cycle (cycleStep T.base (T.lastOffset+2))) (fresh 1) := by
    rw [indexT]
    exact B.symmetric (middleBlue 1)
  let F := T.append slackT 2 (Or.inr rfl) roomT (fresh 1) (inE 1) nextFresh leftT rightT
  have lastF : F.lastOffset=T.lastOffset+2 := T.append_last_offset slackT 2 (Or.inr rfl) roomT
    (fresh 1) (inE 1) nextFresh leftT rightT
  have oldEndFree : ∀ i,S.outer (Fin.last S.anchors)≠T.outer i :=
    S.replaceLast_frees_old_end (fresh 0) (inE 0) (oldAvoid 0) replaceEdge
  have oldEndFresh : ∀ i,S.outer (Fin.last S.anchors)≠F.outer i :=
    T.append_avoids slackT 2 (Or.inr rfl) roomT (fresh 1) (inE 1) nextFresh leftT rightT
      (S.outer (Fin.last S.anchors)) oldEndFree (Ne.symm (oldAvoid 1 _))
  have endF : F.outer (Fin.last F.anchors)=fresh 1 := by
    change Fin.lastCases (fresh 1) T.outer (Fin.last (T.anchors+1))=fresh 1
    rw [Fin.lastCases_last]
  have indexF : cycleStep F.base (F.lastOffset+2)=cycleStep W.base (W.lastOffset+3) := by
    apply congrArg (cycleStep W.base)
    rw [lastF,lastT]
    omega
  have slackF : F.anchors+1<m := by change W.anchors-1+1+1<m;omega
  have roomF : F.lastOffset+2+4≤P.length := by rw [lastF,lastT];omega
  have leftF : B.Adj (F.outer (Fin.last F.anchors)) (P.cycle (cycleStep F.base (F.lastOffset+2))) := by
    rw [endF,indexF]
    exact afterBlue 1
  have rightF : B.Adj (P.cycle (cycleStep F.base (F.lastOffset+2))) (S.outer (Fin.last S.anchors)) := by
    rw [indexF,endEq]
    simpa only [cycleStep_add] using B.symmetric forward
  let grown := F.append slackF 2 (Or.inr rfl) roomF (S.outer (Fin.last S.anchors)) (S.outer_mem _)
    oldEndFresh leftF rightF
  have impossible := P.maximum grown
  change W.anchors-1+1+1≤W.anchors at impossible
  omega

theorem recruit_window_span {m : Nat} (six : 6≤m) (G H : Graph (3*m+1))
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (noGodd : ¬ContainsExact G (2*m+1)) (noHodd : ¬ContainsExact H (2*m+1))
    (noGeven : ¬ContainsExact G (2*m+2)) (noHeven : ¬ContainsExact H (2*m+2)) :
    ∃ P : Prepared G H m,
      P.window.lastOffset+4≤P.length ∧ P.window.lastOffset+2≤2*P.window.anchors ∧
      (P.window.anchors+1<m → P.length≤P.window.lastOffset+6 ∧
      (P.length=P.window.lastOffset+6 →
        ∃ k,P.path.vertex k=P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (P.length-1)))) := by
  obtain ⟨P,forced⟩ := recruit_two_endpoint_contacts six G H covers noGodd noHodd noGeven noHeven
  have bounds := P.window.last_offset_bounds P.four
  refine ⟨P,bounds.1,bounds.2,?_⟩
  intro slack
  by_cases room : P.window.lastOffset+6≤P.length
  · obtain ⟨fresh,distinct,inE,avoid,contacts,ends⟩ := forced slack room
    have back := (ends _ (Or.inl rfl)).2 1 (Or.inl rfl)
    have used := predecessor_used P covers slack room fresh distinct inE avoid contacts back.2
    have two : 2≤P.window.anchors := by
      have positive := P.window.positive
      by_cases one : P.window.anchors=1
      · exact False.elim (single_anchor_impossible P covers one slack room fresh distinct inE avoid contacts back.2)
      · omega
    have lastStep := last_step_one_of_predecessor P two room used
    have bound : P.length≤P.window.lastOffset+6 := by
      apply Classical.byContradiction
      intro longer
      exact span_extension_impossible P covers two slack (by omega) lastStep fresh distinct inE avoid contacts back.1
    exact ⟨bound,fun _ => used⟩
  · refine ⟨by omega,?_⟩
    intro equal
    exact False.elim (room (by omega))

#check recruit_window_span
#print axioms recruit_window_span
end Erdos556External.AlternatingCycleWindow
