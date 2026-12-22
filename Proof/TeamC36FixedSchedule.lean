module
public meta import Lean.PrivateName
import all TeamC36Data
import all TeamC36Bicycle
import all TeamC36Profile
import all TeamC36CyclicNumbers

/-! Christian Hissibini, private candidate. An order row checks
the real size of the separator, the chosen degree threshold and
the exterior connection schedule. -/
namespace Erdos556External.TeamC36FixedSchedule

open Even47Numerics TeamC36CyclicNumbers
open EvenPaidNumerics (paidCut paidCut_swap)
set_option autoImplicit false

open TeamC36Rows TeamC36Tables

private theorem from_rows_named (k : Nat) (exactK : k=18) (values degree links : Nat → Nat)
    (threshold width : Nat → Nat → Nat)
    (evidence : Nat→Nat→Nat→Option TeamC36CutCheck.Certificate)
    (rows : (List.range (order k+1)).all (row k values degree links threshold width evidence)=true)
    (last : 3*values (order k)<pairs (order k)) : ∃ S : Schedule k,S.core.degree=degree ∧ S.core.links=links := by
  have baseExact : base k=70 := by rw [exactK]; decide
  have endBound : 71≤order k := by rw [exactK]; decide
  have at_row (s : Nat) (inside : s≤order k) : row k values degree links threshold width evidence s=true :=
    List.all_eq_true.mp rows s (List.mem_range.mpr (by omega))
  have above (s : Nat) (lower : base k<s) (upper : s≤order k) (regular : s≠71) :
      (decide (values (s-1)+(degree s-1)≤values s ∧ triangleCap k s≤values s ∧ links s≤26) &&
        ((List.range (links s)).all (fun t => checksCut values s (degree s) t evidence) &&
          orderRow s (degree s) (links s) (threshold s) (width s)))=true := by
    have notBase : s≠70 := by omega
    simpa only [row, ite_eq_right notBase, ite_eq_right regular, ite_eq_right (Nat.not_le.mpr lower)] using at_row s upper
  have budgets (s : Nat) (lower : base k<s) (upper : s≤order k) (regular : s≠71) :
      values (s-1)+(degree s-1)≤values s ∧ triangleCap k s≤values s ∧ links s≤26 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (above s lower upper regular)).1
  let plans (s : Nat) (lower : base k<s) (upper : s≤order k) (regular : s≠71) :
      OrderPlan s (degree s) (links s) :=
    order_row_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (above s lower upper regular)).2).2
  have sorted (s t a b : Nat) (lower : base k<s) (upper : s≤order k) (regular : s≠71)
      (few : t<links s) (mass : a+b=s+t) (room : degree s+1≤a) (ordered : a≤b) :
      TeamC36CutCheck.Paid values s (degree s) t a b := by
    have remaining := (Bool.and_eq_true_iff.mp (above s lower upper regular)).2
    have allCuts := (Bool.and_eq_true_iff.mp remaining).1
    have testCut := List.all_eq_true.mp allCuts t (List.mem_range.mpr few)
    have minimum := (plans s lower upper regular).degree
    have maxLinks := (budgets s lower upper regular).2.2
    have startBound : firstSide (degree s) t≤a := by
      unfold firstSide
      exact Nat.max_le.mpr ⟨by omega,room⟩
    have endBound : a≤(s+t)/2 := by omega
    unfold checksCut at testCut
    have test := List.all_eq_true.mp testCut (a-firstSide (degree s) t) (List.mem_range.mpr (by omega))
    dsimp only at test
    rw [show firstSide (degree s) t+(a-firstSide (degree s) t)=a by omega,
      show s+t-a=b by omega] at test
    rcases Bool.or_eq_true_iff.mp test with paid | checked
    · exact TeamC36CutCheck.reflected (c := none) (by simpa [TeamC36CutCheck.reflects,TeamC36OldCut.reflects] using paid)
    exact TeamC36CutCheck.reflected checked
  let P : TeamC36Profile.Profile k :=
    { cap := values
      degree := degree
      links := links
      small := by
        intro s inside notBase
        have within : s≤order k := by unfold base at inside; unfold order; omega
        have regular : s≠71 := by omega
        exact of_decide_eq_true (by simpa only [row, ite_eq_right notBase, ite_eq_right regular, ite_eq_left inside] using at_row s within)
      step := fun s lower upper regular => (budgets s lower upper regular).1
      triangle := fun s lower upper regular => (budgets s lower upper regular).2.1
      linksBound := fun s lower upper regular => (budgets s lower upper regular).2.2
      cut := by
        intro s t a b lower upper regular few mass left right
        by_cases ordered : a≤b
        · exact sorted s t a b lower upper regular few mass left ordered
        exact (sorted s t b a lower upper regular few (by omega) right (by omega)).swap
      terminal := last
      exceptional70 := by
        have test := at_row 70 (by omega)
        change decide (values 70=1207)=true at test
        exact of_decide_eq_true test
      exceptional71 := by
        have test := at_row 71 endBound
        change decide (values 71=1226)=true at test
        exact of_decide_eq_true test }
  exact ⟨⟨P,plans⟩,rfl,rfl⟩


macro "c36RowsFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `TeamC36Data name.getId))

theorem schedule : ∃ S : Schedule 18,S.core.degree=degrees ∧ S.core.links=links :=
  from_rows_named 18 rfl values degrees links thresholds widths evidence
    (c36RowsFact% Erdos556External.TeamC36Data.rows) (by decide)

private theorem checked : ∀ s : Fin 142,72≤s.val →
    TeamC36Bicycle.Budget s.val (degrees s.val) (links s.val) := by decide +kernel

theorem rowBudget (s : Nat) (lower : 72≤s) (upper : s≤141) :
    TeamC36Bicycle.Budget s (degrees s) (links s) := checked ⟨s,by omega⟩ lower

#print axioms schedule
#print axioms rowBudget
end Erdos556External.TeamC36FixedSchedule
