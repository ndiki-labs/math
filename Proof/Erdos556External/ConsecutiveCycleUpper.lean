module
import all Erdos556External.AlternatingWindowFullClosure
import all Erdos556External.ConsecutiveCycleRequirement

/-! Private #556, Christian Hissibini. Necessary consecutive-cycle bound
for m>=6. All graph existence premises discharged by actual recruitment,
extension and closure. Candidate until independent fresh/native replay.
-/
namespace Erdos556External.AlternatingCycleWindow
open RamseyC9 ExteriorBlockReduction ConsecutiveCycleRequirement
set_option autoImplicit false

theorem Prepared.used_predecessor_span_bound {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (room : P.window.lastOffset+6≤P.length)
    (used : ∃ k,P.path.vertex k=P.cycle
      (cycleStep (cycleStep P.window.base P.window.lastOffset) (P.length-1))) :
    P.window.lastOffset+3≤2*P.window.anchors := by
  let W := P.window
  have roomW : W.lastOffset+6≤P.length := room
  let pred := if W.lastOffset=0 then P.length-1 else W.lastOffset-1
  have predSmall : pred<P.length := by
    dsimp only [pred]
    split <;> have := P.four <;> omega
  have predEq : cycleStep (cycleStep W.base W.lastOffset) (P.length-1)=cycleStep W.base pred := by
    rw [cycleStep_add]
    by_cases zero : W.lastOffset=0
    · simp only [pred,zero,Nat.zero_add,ite_true]
    · change cycleStep W.base (W.lastOffset+(P.length-1))=cycleStep W.base
        (if W.lastOffset=0 then P.length-1 else W.lastOffset-1)
      rw [ite_eq_right zero,show W.lastOffset+(P.length-1)=(W.lastOffset-1)+P.length by have := P.four;omega,
        ←cycleStep_add,cycleStep_period]
  obtain ⟨k,onPath⟩ := used
  rw [P.path_order] at onPath
  split at onPath
  · exact False.elim (P.outside _ (W.outer_mem _) _ onPath)
  · have kBound : k.val<2*W.anchors+1 := k.isLt
    let i : Fin W.anchors := ⟨k.val/2,by omega⟩
    have same : P.cycle (cycleStep W.base (W.offset i))=P.cycle (cycleStep W.base pred) :=
      onPath.trans (congrArg P.cycle predEq)
    have cap := W.offset_before_last i
    have twice := W.offset_le_twice_index i
    have span := W.span i
    have rotations := cycleRotation_injective W.base
      (show cycleStep W.base (⟨W.offset i,by omega⟩ : Fin P.length).val=
        cycleStep W.base (⟨pred,predSmall⟩ : Fin P.length).val from P.cycle_injective same)
    have coordinates := congrArg (fun j : Fin P.length => j.val) rotations
    change W.offset i=pred at coordinates
    have positive : 1≤W.lastOffset := by
      by_cases zero : W.lastOffset=0
      · have eq : pred=P.length-1 := by simp only [pred,zero,ite_true]
        rw [eq] at coordinates
        have := P.four
        omega
      · omega
    have eq : pred=W.lastOffset-1 := by simp only [pred,ite_eq_right (show W.lastOffset≠0 by omega)]
    rw [eq] at coordinates
    have notLast : i.val≠W.anchors-1 := by
      intro equal
      have index : i=W.lastIndex := Fin.ext equal
      have value : W.offset i=W.lastOffset := congrArg W.offset index
      omega
    have earlier : i.val+2≤W.anchors := by have := i.isLt;omega
    change W.lastOffset+3≤2*W.anchors
    omega

theorem Prepared.blue_cycle_maximum {N m : Nat} {G H : Graph N} (P : Prepared G H m) :
    ¬(if P.red_first then H else G).HasCycleAtLeast (P.length+1) := by
  cases flag : P.red_first
  · simpa [flag] using P.max_first
  · simpa [flag] using P.max_second

theorem Prepared.reject_long_blue_cycle {N m n : Nat} {G H : Graph N}
    (P : Prepared G H m) (long : P.length<n)
    (actual : ContainsExact (if P.red_first then H else G) n) : False := by
  obtain ⟨vertices,distinct,rim⟩ := actual
  exact P.blue_cycle_maximum ⟨n,by omega,vertices,distinct,rim⟩

theorem consecutive_pair_from_cover {m : Nat} (six : 6≤m) (G H : Graph (3*m+1))
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y) :
    (ContainsExact G (2*m+1) ∨ ContainsExact H (2*m+1)) ∨
    (ContainsExact G (2*m+2) ∨ ContainsExact H (2*m+2)) := by
  apply Classical.byContradiction
  intro missing
  have noGodd : ¬ContainsExact G (2*m+1) := fun c => missing (Or.inl (Or.inl c))
  have noHodd : ¬ContainsExact H (2*m+1) := fun c => missing (Or.inl (Or.inr c))
  have noGeven : ¬ContainsExact G (2*m+2) := fun c => missing (Or.inr (Or.inl c))
  have noHeven : ¬ContainsExact H (2*m+2) := fun c => missing (Or.inr (Or.inr c))
  obtain ⟨P,room,bound,span,fourTail,threeTail⟩ :=
    recruit_full_window_closure six G H covers noGodd noHodd noGeven noHeven
  have notThree : P.window.lastOffset+4≠P.length := by
    intro boundary
    rcases threeTail boundary with odd | even
    · exact P.reject_long_blue_cycle (by omega) odd
    · exact P.reject_long_blue_cycle (by omega) even
  have roomFive : P.window.lastOffset+5≤P.length := by omega
  have actual := fourTail roomFive
  have notFour : P.window.lastOffset+5≠P.length := by
    intro boundary
    exact P.reject_long_blue_cycle (by omega) actual
  have roomSix : P.window.lastOffset+6≤P.length := by omega
  have saturated : P.window.anchors+1=m := by
    have bounded := P.window.bounded
    by_cases slack : P.window.anchors+1<m
    · have cap := span slack
      have equal : P.length=P.window.lastOffset+6 := by omega
      have sharper := P.used_predecessor_span_bound roomSix (cap.2 equal)
      exact False.elim (P.reject_long_blue_cycle (by omega) actual)
    · omega
  have length : 2*P.window.anchors+4=2*m+2 := by omega
  rw [length] at actual
  cases flag : P.red_first
  · exact noGeven (by simpa [flag] using actual)
  · exact noHeven (by simpa [flag] using actual)

theorem upper_of_six {m : Nat} (six : 6≤m) : Upper m := by
  intro paint symmetric
  let G : Graph (3*m+1) := {
    Adj := fun x y => x≠y ∧ paint x y=true
    symmetric := fun edge => ⟨Ne.symm edge.1,(symmetric _ _).trans edge.2⟩
    loopless := fun x edge => edge.1 rfl }
  let H : Graph (3*m+1) := {
    Adj := fun x y => x≠y ∧ paint x y=false
    symmetric := fun edge => ⟨Ne.symm edge.1,(symmetric _ _).trans edge.2⟩
    loopless := fun x edge => edge.1 rfl }
  have covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y := by
    intro x y different
    cases shade : paint x y
    · exact Or.inr ⟨different,shade⟩
    · exact Or.inl ⟨different,shade⟩
  have liftTrue (n : Nat) (given : ContainsExact G n) : TwoColourCycle n paint := by
    obtain ⟨order,orderDistinct,edges⟩ := given
    exact ⟨order,orderDistinct,true,fun i => (edges i).2⟩
  have liftFalse (n : Nat) (given : ContainsExact H n) : TwoColourCycle n paint := by
    obtain ⟨order,orderDistinct,edges⟩ := given
    exact ⟨order,orderDistinct,false,fun i => (edges i).2⟩
  rcases consecutive_pair_from_cover six G H covers with odd | even
  · exact Or.inl (odd.elim (liftTrue _) (liftFalse _))
  · exact Or.inr (even.elim (liftTrue _) (liftFalse _))

#check upper_of_six
#print axioms upper_of_six
end Erdos556External.AlternatingCycleWindow
