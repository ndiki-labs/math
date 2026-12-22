module
public meta import Lean.PrivateName
import all Erdos556External.OddShortRamp72LateAdvance
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini, private. A necessary premise of the actual
colouring proof for the shorter odd ramp. -/
namespace Erdos556External.OddFiniteShort72Detours

open FiniteBooleanRows OddRamp83ExteriorRoutes OddShortRamp72LateAdvance
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "detourFact%" theoremName:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddShortRamp72LateAdvance theoremName.getId))

private def row (sectors i : Nat) : Bool :=
  let p := 17+i
  (List.range (width p sectors-8)).all fun j =>
    (detourFact% Erdos556External.OddShortRamp72LateAdvance.detourOK) 72 sectors p (7+j)

private theorem three_0 : slice 132 16 (row 3) 0=true := by decide +kernel
private theorem three_1 : slice 132 16 (row 3) 1=true := by decide +kernel
private theorem three_2 : slice 132 16 (row 3) 2=true := by decide +kernel
private theorem three_3 : slice 132 16 (row 3) 3=true := by decide +kernel
private theorem three_4 : slice 132 16 (row 3) 4=true := by decide +kernel
private theorem three_5 : slice 132 16 (row 3) 5=true := by decide +kernel
private theorem three_6 : slice 132 16 (row 3) 6=true := by decide +kernel
private theorem three_7 : slice 132 16 (row 3) 7=true := by decide +kernel
private theorem three_8 : slice 132 16 (row 3) 8=true := by decide +kernel

private theorem three : (List.range 132).all (row 3)=true := by
  apply of_slices (width:=16) (by decide)
  intro j hj
  change j<9 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact three_0
  · exact three_1
  · exact three_2
  · exact three_3
  · exact three_4
  · exact three_5
  · exact three_6
  · exact three_7
  · exact three_8

private theorem four_0 : slice 132 16 (row 4) 0=true := by decide +kernel
private theorem four_1 : slice 132 16 (row 4) 1=true := by decide +kernel
private theorem four_2 : slice 132 16 (row 4) 2=true := by decide +kernel
private theorem four_3 : slice 132 16 (row 4) 3=true := by decide +kernel
private theorem four_4 : slice 132 16 (row 4) 4=true := by decide +kernel
private theorem four_5 : slice 132 16 (row 4) 5=true := by decide +kernel
private theorem four_6 : slice 132 16 (row 4) 6=true := by decide +kernel
private theorem four_7 : slice 132 16 (row 4) 7=true := by decide +kernel
private theorem four_8 : slice 132 16 (row 4) 8=true := by decide +kernel

private theorem four : (List.range 132).all (row 4)=true := by
  apply of_slices (width:=16) (by decide)
  intro j hj
  change j<9 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact four_0
  · exact four_1
  · exact four_2
  · exact four_3
  · exact four_4
  · exact four_5
  · exact four_6
  · exact four_7
  · exact four_8

private theorem table (sectors : Nat) (allowed : sectors=3 ∨ sectors=4) :
    (List.range 132).all (row sectors)=true := by
  rcases allowed with rfl|rfl
  · exact three
  exact four

private theorem margin_mono(m sectors p q a : Nat) (large : 72≤m)
    (H : (detourFact% Erdos556External.OddShortRamp72LateAdvance.margin) 72 sectors p q a) :
    (detourFact% Erdos556External.OddShortRamp72LateAdvance.margin) m sectors p q a := by
  have slope : degreeFloor 72 sectors≤degreeFloor m sectors := by
    unfold degreeFloor
    omega
  change 3*(a-1)+3*q+(p+q+1)/((q+1)/4)<surplus sectors+p+2 ∧
    a*((p+5)/2)/2+a*((q+2)/2)<surplus sectors+(a-4)*degreeFloor 72 sectors+p+q+2 at H
  change 3*(a-1)+3*q+(p+q+1)/((q+1)/4)<surplus sectors+p+2 ∧
    a*((p+5)/2)/2+a*((q+2)/2)<surplus sectors+(a-4)*degreeFloor m sectors+p+q+2
  refine ⟨H.1,?_⟩
  have more := Nat.mul_le_mul_left (a-4) slope
  have old := H.2
  omega

private theorem cell_mono (m sectors p q : Nat) (large : 72≤m)
    (H : (detourFact% Erdos556External.OddShortRamp72LateAdvance.detourOK) 72 sectors p q=true) :
    (detourFact% Erdos556External.OddShortRamp72LateAdvance.detourOK) m sectors p q=true := by
  change (decide ((detourFact% Erdos556External.OddShortRamp72LateAdvance.margin) 72 sectors p q 4) ||
    (decide ((detourFact% Erdos556External.OddShortRamp72LateAdvance.margin) 72 sectors p q 5) ||
     decide ((detourFact% Erdos556External.OddShortRamp72LateAdvance.margin) 72 sectors p q 6)))=true at H
  change (decide ((detourFact% Erdos556External.OddShortRamp72LateAdvance.margin) m sectors p q 4) ||
    (decide ((detourFact% Erdos556External.OddShortRamp72LateAdvance.margin) m sectors p q 5) ||
     decide ((detourFact% Erdos556External.OddShortRamp72LateAdvance.margin) m sectors p q 6)))=true
  rcases Bool.or_eq_true_iff.mp H with four|other
  · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true (margin_mono m sectors p q 4 large (of_decide_eq_true four))))
  rcases Bool.or_eq_true_iff.mp other with five|six
  · exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.or_eq_true_iff.mpr
      (Or.inl (decide_eq_true (margin_mono m sectors p q 5 large (of_decide_eq_true five))))))
  exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.or_eq_true_iff.mpr
    (Or.inr (decide_eq_true (margin_mono m sectors p q 6 large (of_decide_eq_true six))))))

theorem all_detours (m sectors : Nat) (large : 72≤m) (small : m≤75)
    (allowed : sectors=3 ∨ sectors=4) :
    OddShortRamp72LateAdvance.verify m sectors=true := by
  apply List.all_eq_true.mpr
  intro i inside
  have bound := List.mem_range.mp inside
  have old := List.all_eq_true.mp (table sectors allowed) i (List.mem_range.mpr (by omega))
  apply List.all_eq_true.mpr
  intro j fits
  have atBase := List.all_eq_true.mp old j fits
  exact cell_mono _ _ _ _ large atBase

#print axioms all_detours


end Erdos556External.OddFiniteShort72Detours
