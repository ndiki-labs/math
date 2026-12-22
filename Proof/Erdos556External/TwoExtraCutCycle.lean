module
import all Erdos556External.NucleusWitnessCycle
import all RamseyC9.LongCycle13

/-! Private #556, Christian Hissibini.
Necessary red-nuclei branch: construct the odd cycle through two extra
vertices and a complete cut. Three actual, distinct reserved Q-slots are
chosen outside two exceptional contacts and extended to an injective order.
No graph enumeration. WIP, not admitted.
-/
namespace Erdos556External.TwoExtraCutCycle
open RamseyC9
set_option autoImplicit false

private theorem one_exception {m : Nat} (positive : 0<m) (good : Fin m → Prop)
    (oneBad : ∀ i j,¬good i → ¬good j → i=j) :
    ∃ excluded : Fin m,∀ i,i≠excluded → good i := by
  classical
  by_cases all : ∀ i,good i
  · exact ⟨⟨0,positive⟩,fun i _ => all i⟩
  · obtain ⟨excluded,bad⟩ := Classical.not_forall.mp all
    refine ⟨excluded,?_⟩
    intro i different
    apply Classical.byContradiction
    intro missing
    exact different (oneBad i excluded missing bad)

private theorem complete_three_prefix {m : Nat} (three : 3≤m)
    (headSlots : Fin 3 → Fin m) (distinct : Function.Injective headSlots) :
    ∃ order : Fin m → Fin m,Function.Injective order ∧
      ∀ i : Fin 3,order ⟨i.val,by have := i.isLt;omega⟩=headSlots i := by
  let excluded := [headSlots 0,headSlots 1,headSlots 2]
  obtain ⟨rest,restDistinct,restFresh⟩ := choose_indices (s:=m-3) excluded
    (by simp [excluded];omega)
  have prefixIn (i : Fin 3) : headSlots i∈excluded := by
    have finiteCases : ∀ i : Fin 3,i=0 ∨ i=1 ∨ i=2 := by decide
    rcases finiteCases i with rfl | rfl | rfl <;> simp [excluded]
  let order := fun i : Fin m =>
    if first : i.val<3 then headSlots ⟨i.val,first⟩
    else rest ⟨i.val-3,by have := i.isLt;omega⟩
  have firstPart (i : Fin m) (small : i.val<3) :
      order i=headSlots ⟨i.val,small⟩ := dite_eq_left small
  have restPart (i : Fin m) (large : ¬i.val<3) :
      order i=rest ⟨i.val-3,by have := i.isLt;omega⟩ := dite_eq_right large
  refine ⟨order,?_,?_⟩
  · intro i j equal
    by_cases firstI : i.val<3
    · by_cases firstJ : j.val<3
      · rw [firstPart i firstI,firstPart j firstJ] at equal
        have values := congrArg (fun k : Fin 3 => k.val) (distinct equal)
        exact Fin.ext values
      · rw [firstPart i firstI,restPart j firstJ] at equal
        exact False.elim (restFresh _ (equal ▸ prefixIn _))
    · by_cases firstJ : j.val<3
      · rw [restPart i firstI,firstPart j firstJ] at equal
        exact False.elim (restFresh _ (equal.symm ▸ prefixIn _))
      · rw [restPart i firstI,restPart j firstJ] at equal
        have values := congrArg (fun k : Fin (m-3) => k.val) (restDistinct equal)
        exact Fin.ext (by change i.val-3=j.val-3 at values;omega)
  · intro i
    exact firstPart _ i.isLt

private theorem outer_order {N m : Nat} (four : 4≤m)
    (P : Fin (m-1) → Fin N) (distinct : Function.Injective P)
    (x y : Fin N) (different : x≠y) (outside : ∀ i,P i≠x ∧ P i≠y)
    (p : Fin (m-1)) :
    ∃ outer : Fin (m+1) → Fin N,Function.Injective outer ∧
      outer ⟨0,by omega⟩=x ∧ outer ⟨2,by omega⟩=y ∧
      outer (Fin.last m)=P p ∧
      ∀ i,i.val≠0 → i.val≠2 → ∃ j,outer i=P j := by
  let rotate := cycleStep p 1
  let ordered := fun i : Fin (m-1) => P (cycleStep rotate i.val)
  have orderedDistinct : Function.Injective ordered :=
    distinct.comp (cycleRotation_injective rotate)
  have orderedAway (i) : ordered i≠x ∧ ordered i≠y := outside _
  let slot := fun i : Fin (m+1) =>
    (⟨if i.val≤1 then 0 else i.val-2,by
      have bound := i.isLt
      split <;> omega⟩ : Fin (m-1))
  have slotDistinct (i j : Fin (m+1)) (iZero : i.val≠0) (iTwo : i.val≠2)
      (jZero : j.val≠0) (jTwo : j.val≠2) (equal : slot i=slot j) : i=j := by
    have values := congrArg (fun k : Fin (m-1) => k.val) equal
    change (if i.val≤1 then 0 else i.val-2)=(if j.val≤1 then 0 else j.val-2) at values
    apply Fin.ext
    by_cases lowI : i.val≤1 <;> by_cases lowJ : j.val≤1 <;> simp [lowI,lowJ] at values <;> omega
  let outer := fun i : Fin (m+1) =>
    if i.val=0 then x else if i.val=2 then y else ordered (slot i)
  have atZero (i : Fin (m+1)) (zero : i.val=0) : outer i=x := by simp only [outer,zero,ite_eq_left]
  have atTwo (i : Fin (m+1)) (two : i.val=2) : outer i=y := by
    have zero : i.val≠0 := by omega
    simp only [outer,ite_eq_right zero,ite_eq_left two]
  have atP (i : Fin (m+1)) (zero : i.val≠0) (two : i.val≠2) :
      outer i=ordered (slot i) := by simp only [outer,ite_eq_right zero,ite_eq_right two]
  have outerDistinct : Function.Injective outer := by
    intro i j equal
    by_cases iZero : i.val=0
    · by_cases jZero : j.val=0
      · exact Fin.ext (iZero.trans jZero.symm)
      · rw [atZero i iZero] at equal
        by_cases jTwo : j.val=2
        · exact False.elim (different (equal.trans (atTwo j jTwo)))
        · exact False.elim ((orderedAway (slot j)).1 ((atP j jZero jTwo).symm.trans equal.symm))
    · by_cases iTwo : i.val=2
      · rw [atTwo i iTwo] at equal
        by_cases jZero : j.val=0
        · exact False.elim (different ((equal.trans (atZero j jZero)).symm))
        by_cases jTwo : j.val=2
        · exact Fin.ext (iTwo.trans jTwo.symm)
        · exact False.elim ((orderedAway (slot j)).2 ((atP j jZero jTwo).symm.trans equal.symm))
      · rw [atP i iZero iTwo] at equal
        by_cases jZero : j.val=0
        · exact False.elim ((orderedAway (slot i)).1 (equal.trans (atZero j jZero)))
        by_cases jTwo : j.val=2
        · exact False.elim ((orderedAway (slot i)).2 (equal.trans (atTwo j jTwo)))
        · rw [atP j jZero jTwo] at equal
          exact slotDistinct i j iZero iTwo jZero jTwo (orderedDistinct equal)
  have atLast : outer (Fin.last m)=P p := by
    rw [atP _ (by change m≠0;omega) (by change m≠2;omega)]
    have lastSlot : slot (Fin.last m)=(⟨m-2,by omega⟩ : Fin (m-1)) := by
      apply Fin.ext
      change (if m≤1 then 0 else m-2)=m-2
      rw [ite_eq_right (by omega)]
    change P (cycleStep rotate (slot (Fin.last m)).val)=P p
    rw [lastSlot]
    apply congrArg P
    change cycleStep (cycleStep p 1) (m-2)=p
    rw [cycleStep_add,show 1+(m-2)=m-1 by omega,cycleStep_period]
  refine ⟨outer,outerDistinct,atZero _ rfl,atTwo _ rfl,atLast,?_⟩
  intro i zero two
  exact ⟨cycleStep rotate (slot i).val,atP i zero two⟩

theorem cycle_from_two_almost_complete_extra_vertices {N m : Nat} (six : 6≤m)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (P : Fin (m-1) → Fin N) (Q : Fin m → Fin N)
    (pDistinct : Function.Injective P) (qDistinct : Function.Injective Q)
    (apart : ∀ i j,P i≠Q j) (cut : ∀ i j,colour (P i) (Q j)=c)
    (x y : Fin N) (different : x≠y)
    (awayP : ∀ i,P i≠x ∧ P i≠y) (awayQ : ∀ i,Q i≠x ∧ Q i≠y)
    (fewX : ∀ i j,colour x (Q i)≠c → colour x (Q j)≠c → i=j)
    (fewY : ∀ i j,colour y (Q i)≠c → colour y (Q j)≠c → i=j)
    (p : Fin (m-1)) (closing : colour x (P p)=c) :
    Erdos556.MonochromaticCycle (2*m+1) colour := by
  classical
  obtain ⟨badX,xGood⟩ := one_exception (show 0<m by omega) (fun i => colour x (Q i)=c) fewX
  obtain ⟨badY,yGood⟩ := one_exception (show 0<m by omega) (fun i => colour y (Q i)=c) fewY
  obtain ⟨chosen,chosenDistinct,chosenFresh⟩ := choose_indices (s:=3) [badX,badY] (by simp;omega)
  have common (i : Fin 3) : colour x (Q (chosen i))=c ∧ colour y (Q (chosen i))=c := by
    have notX : chosen i≠badX := by intro equal;exact chosenFresh i (by simp [equal])
    have notY : chosen i≠badY := by intro equal;exact chosenFresh i (by simp [equal])
    exact ⟨xGood _ notX,yGood _ notY⟩
  obtain ⟨qOrder,qOrderDistinct,headSlots⟩ := complete_three_prefix (by omega) chosen chosenDistinct
  have firstThree (i : Fin m) (small : i.val<3) :
      colour x (Q (qOrder i))=c ∧ colour y (Q (qOrder i))=c := by
    have location : qOrder i=chosen ⟨i.val,small⟩ := headSlots ⟨i.val,small⟩
    rw [location]
    exact common _
  obtain ⟨outer,outerDistinct,firstOuter,twoOuter,lastOuter,inP⟩ :=
    outer_order (by omega) P pDistinct x y different awayP p
  let inner := Q ∘ qOrder
  let G := colourGraph colour symmetric c
  have outerX (i : Fin (m+1)) (zero : i.val=0) : outer i=x :=
    (congrArg outer (Fin.ext zero)).trans firstOuter
  have outerY (i : Fin (m+1)) (two : i.val=2) : outer i=y :=
    (congrArg outer (Fin.ext two)).trans twoOuter
  have separate : ∀ i j,outer i≠inner j := by
    intro i j equal
    by_cases zero : i.val=0
    · exact (awayQ (qOrder j)).1 (equal.symm.trans (outerX i zero))
    by_cases two : i.val=2
    · exact (awayQ (qOrder j)).2 (equal.symm.trans (outerY i two))
    obtain ⟨h,atP⟩ := inP i zero two
    exact apart h (qOrder j) (atP.symm.trans equal)
  have leftEdges : ∀ i : Fin m,G.Adj (outer i.castSucc) (inner i) := by
    intro i
    by_cases zero : i.val=0
    · change G.Adj (outer i.castSucc) (Q (qOrder i))
      rw [outerX _ zero]
      exact ⟨Ne.symm (awayQ (qOrder i)).1,(firstThree i (by omega)).1⟩
    by_cases two : i.val=2
    · change G.Adj (outer i.castSucc) (Q (qOrder i))
      rw [outerY _ two]
      exact ⟨Ne.symm (awayQ (qOrder i)).2,(firstThree i (by omega)).2⟩
    obtain ⟨h,atP⟩ := inP i.castSucc zero two
    rw [atP]
    exact ⟨apart h (qOrder i),cut h (qOrder i)⟩
  have rightEdges : ∀ i : Fin m,G.Adj (inner i) (outer i.succ) := by
    intro i
    by_cases two : i.val+1=2
    · change G.Adj (Q (qOrder i)) (outer i.succ)
      rw [outerY _ two]
      apply G.symmetric
      exact ⟨Ne.symm (awayQ (qOrder i)).2,(firstThree i (by omega)).2⟩
    obtain ⟨h,atP⟩ := inP i.succ (by change i.val+1≠0;omega) two
    rw [atP]
    exact G.symmetric ⟨apart h (qOrder i),cut h (qOrder i)⟩
  let path := G.alternatingPath outer inner outerDistinct (qDistinct.comp qOrderDistinct)
    separate leftEdges rightEdges
  have lastEdge : G.Adj (outer (Fin.last m)) (outer 0) := by
    rw [lastOuter,outerX 0 (by simp)]
    exact ⟨(awayP p).1,(symmetric (P p) x).trans closing⟩
  have cycle := G.cycle_embedding_of_closed_path path lastEdge
  exact ⟨path.vertex,path.injective,c,fun i => (cycle i).2⟩

#check cycle_from_two_almost_complete_extra_vertices
#print axioms cycle_from_two_almost_complete_extra_vertices

end Erdos556External.TwoExtraCutCycle
