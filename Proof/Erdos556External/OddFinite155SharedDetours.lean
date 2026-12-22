module
public meta import Lean.PrivateName
import all Erdos556External.OddRamp76LateAdvance
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini, private. One exact table covers the largest
path range and uses the smallest degree floor of this odd band. -/
namespace Erdos556External.OddFinite155SharedDetours

open FiniteBooleanRows OddRamp83ExteriorRoutes OddRamp76LateAdvance
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

macro "detourFact%" theoremName:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddRamp76LateAdvance theoremName.getId))

private def row (sectors i : Nat) : Bool :=
  let p := 17+i
  (List.range (width p sectors-8)).all fun j =>
    (detourFact% Erdos556External.OddRamp76LateAdvance.detourOK) 76 sectors p (7+j)

private theorem tile_3_0 : slice 146 16 (row 3) 0=true := by
  decide +kernel

private theorem tile_3_1 : slice 146 16 (row 3) 1=true := by
  decide +kernel

private theorem tile_3_2 : slice 146 16 (row 3) 2=true := by
  decide +kernel

private theorem tile_3_3 : slice 146 16 (row 3) 3=true := by
  decide +kernel

private theorem tile_3_4 : slice 146 16 (row 3) 4=true := by
  decide +kernel

private theorem tile_3_5 : slice 146 16 (row 3) 5=true := by
  decide +kernel

private theorem tile_3_6 : slice 146 16 (row 3) 6=true := by
  decide +kernel

private theorem tile_3_7 : slice 146 16 (row 3) 7=true := by
  decide +kernel

private theorem tile_3_8 : slice 146 16 (row 3) 8=true := by
  decide +kernel

private theorem tile_3_9 : slice 146 16 (row 3) 9=true := by
  decide +kernel

private theorem sector_3 : (List.range 146).all (row 3)=true := by
  apply of_slices (width:=16) (by decide)
  intro i hi
  change i<10 at hi
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tile_3_0
  · exact tile_3_1
  · exact tile_3_2
  · exact tile_3_3
  · exact tile_3_4
  · exact tile_3_5
  · exact tile_3_6
  · exact tile_3_7
  · exact tile_3_8
  · exact tile_3_9

private theorem tile_4_0 : slice 146 16 (row 4) 0=true := by
  decide +kernel

private theorem tile_4_1 : slice 146 16 (row 4) 1=true := by
  decide +kernel

private theorem tile_4_2 : slice 146 16 (row 4) 2=true := by
  decide +kernel

private theorem tile_4_3 : slice 146 16 (row 4) 3=true := by
  decide +kernel

private theorem tile_4_4 : slice 146 16 (row 4) 4=true := by
  decide +kernel

private theorem tile_4_5 : slice 146 16 (row 4) 5=true := by
  decide +kernel

private theorem tile_4_6 : slice 146 16 (row 4) 6=true := by
  decide +kernel

private theorem tile_4_7 : slice 146 16 (row 4) 7=true := by
  decide +kernel

private theorem tile_4_8 : slice 146 16 (row 4) 8=true := by
  decide +kernel

private theorem tile_4_9 : slice 146 16 (row 4) 9=true := by
  decide +kernel

private theorem sector_4 : (List.range 146).all (row 4)=true := by
  apply of_slices (width:=16) (by decide)
  intro i hi
  change i<10 at hi
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tile_4_0
  · exact tile_4_1
  · exact tile_4_2
  · exact tile_4_3
  · exact tile_4_4
  · exact tile_4_5
  · exact tile_4_6
  · exact tile_4_7
  · exact tile_4_8
  · exact tile_4_9

private theorem tile_5_0 : slice 146 16 (row 5) 0=true := by
  decide +kernel

private theorem tile_5_1 : slice 146 16 (row 5) 1=true := by
  decide +kernel

private theorem tile_5_2 : slice 146 16 (row 5) 2=true := by
  decide +kernel

private theorem tile_5_3 : slice 146 16 (row 5) 3=true := by
  decide +kernel

private theorem tile_5_4 : slice 146 16 (row 5) 4=true := by
  decide +kernel

private theorem tile_5_5 : slice 146 16 (row 5) 5=true := by
  decide +kernel

private theorem tile_5_6 : slice 146 16 (row 5) 6=true := by
  decide +kernel

private theorem tile_5_7 : slice 146 16 (row 5) 7=true := by
  decide +kernel

private theorem tile_5_8 : slice 146 16 (row 5) 8=true := by
  decide +kernel

private theorem tile_5_9 : slice 146 16 (row 5) 9=true := by
  decide +kernel

private theorem sector_5 : (List.range 146).all (row 5)=true := by
  apply of_slices (width:=16) (by decide)
  intro i hi
  change i<10 at hi
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tile_5_0
  · exact tile_5_1
  · exact tile_5_2
  · exact tile_5_3
  · exact tile_5_4
  · exact tile_5_5
  · exact tile_5_6
  · exact tile_5_7
  · exact tile_5_8
  · exact tile_5_9

private theorem table (sectors : Nat) (allowed : sectors=3 ∨ sectors=4 ∨ sectors=5) :
    (List.range 146).all (row sectors)=true := by
  rcases allowed with rfl|rfl|rfl
  · exact sector_3
  · exact sector_4
  exact sector_5

private theorem margin_mono (m sectors p q a : Nat) (large : 76≤m)
    (H : (detourFact% Erdos556External.OddRamp76LateAdvance.margin) 76 sectors p q a) :
    (detourFact% Erdos556External.OddRamp76LateAdvance.margin) m sectors p q a := by
  have slope : degreeFloor 76 sectors≤degreeFloor m sectors := by
    unfold degreeFloor
    split <;> omega
  change 3*(a-1)+3*q+(p+q+1)/((q+1)/4)<surplus sectors+p+2 ∧
    a*((p+5)/2)/2+a*((q+2)/2)<surplus sectors+(a-4)*degreeFloor 76 sectors+p+q+2 at H
  change 3*(a-1)+3*q+(p+q+1)/((q+1)/4)<surplus sectors+p+2 ∧
    a*((p+5)/2)/2+a*((q+2)/2)<surplus sectors+(a-4)*degreeFloor m sectors+p+q+2
  refine ⟨H.1,?_⟩
  have more := Nat.mul_le_mul_left (a-4) slope
  have old := H.2
  omega

private theorem cell_mono (m sectors p q : Nat) (large : 76≤m)
    (H : (detourFact% Erdos556External.OddRamp76LateAdvance.detourOK) 76 sectors p q=true) :
    (detourFact% Erdos556External.OddRamp76LateAdvance.detourOK) m sectors p q=true := by
  change (decide ((detourFact% Erdos556External.OddRamp76LateAdvance.margin) 76 sectors p q 4) ||
    (decide ((detourFact% Erdos556External.OddRamp76LateAdvance.margin) 76 sectors p q 5) ||
     decide ((detourFact% Erdos556External.OddRamp76LateAdvance.margin) 76 sectors p q 6)))=true at H
  change (decide ((detourFact% Erdos556External.OddRamp76LateAdvance.margin) m sectors p q 4) ||
    (decide ((detourFact% Erdos556External.OddRamp76LateAdvance.margin) m sectors p q 5) ||
     decide ((detourFact% Erdos556External.OddRamp76LateAdvance.margin) m sectors p q 6)))=true
  rcases Bool.or_eq_true_iff.mp H with four|other
  · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true (margin_mono m sectors p q 4 large (of_decide_eq_true four))))
  rcases Bool.or_eq_true_iff.mp other with five|six
  · exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.or_eq_true_iff.mpr
      (Or.inl (decide_eq_true (margin_mono m sectors p q 5 large (of_decide_eq_true five))))))
  exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.or_eq_true_iff.mpr
    (Or.inr (decide_eq_true (margin_mono m sectors p q 6 large (of_decide_eq_true six))))))

theorem all_detours (m sectors : Nat) (large : 76≤m) (small : m≤82)
    (allowed : sectors=3 ∨ sectors=4 ∨ sectors=5) :
    OddRamp76LateAdvance.verify m sectors=true := by
  apply List.all_eq_true.mpr
  intro i inside
  have bound := List.mem_range.mp inside
  have old := List.all_eq_true.mp (table sectors allowed) i (List.mem_range.mpr (by omega))
  apply List.all_eq_true.mpr
  intro j fits
  have atBase := List.all_eq_true.mp old j fits
  exact cell_mono _ _ _ _ large atBase

#print axioms all_detours
end Erdos556External.OddFinite155SharedDetours
