module
import all TeamC60Profile
import all C62ChargedDetourNumbers

/-! Christian Hissibini, private candidate. An order row checks
the real size of the separator, the chosen degree threshold and
the exterior connection schedule. -/
namespace Erdos556External.TeamC60Rows

open Even47Numerics C62ChargedDetourNumbers
open EvenPaidNumerics (paidCut paidCut_swap)
set_option autoImplicit false

structure Schedule (k : Nat) where
  core : TeamC60Profile.Profile k
  plans : ∀ s, base k<s → s≤order k → s≠119 → OrderPlan k s (core.degree s) (core.links s)

def firstSide (d t : Nat) : Nat := max (t+1) (d+1)

def checksCut (values : Nat → Nat) (s d t : Nat)
    (evidence : Nat→Nat→Nat→Option TeamC60CutCheck.Certificate) : Bool :=
  (List.range ((s+t)/2+1-firstSide d t)).all fun j =>
    let a := firstSide d t+j
    decide (paidCut values t a (s+t-a)≤values s) ||
      TeamC60CutCheck.reflects values s d t a (s+t-a) (evidence s t a)

def row (k : Nat) (values degree links : Nat → Nat) (threshold width : Nat → Nat → Nat)
    (evidence : Nat→Nat→Nat→Option TeamC60CutCheck.Certificate)
    (s : Nat) : Bool :=
  if s=118 then decide (values s=3451)
  else if s=119 then decide (values s=3482)
  else if s≤base k then decide (smallCap k s≤values s)
  else
    decide (values (s-1)+(degree s-1)≤values s ∧ triangleCap k s≤values s ∧ links s≤26) &&
      ((List.range (links s)).all (fun t => checksCut values s (degree s) t evidence) &&
        orderRow k s (degree s) (links s) (threshold s) (width s))

theorem from_rows (k : Nat) (exactK : k=30) (values degree links : Nat → Nat)
    (threshold width : Nat → Nat → Nat)
    (evidence : Nat→Nat→Nat→Option TeamC60CutCheck.Certificate)
    (rows : (List.range (order k+1)).all (row k values degree links threshold width evidence)=true)
    (last : 3*values (order k)<pairs (order k)) : Nonempty (Schedule k) := by
  have baseExact : base k=118 := by rw [exactK]; decide
  have endBound : 119≤order k := by rw [exactK]; decide
  have at_row (s : Nat) (inside : s≤order k) : row k values degree links threshold width evidence s=true :=
    List.all_eq_true.mp rows s (List.mem_range.mpr (by omega))
  have above (s : Nat) (lower : base k<s) (upper : s≤order k) (regular : s≠119) :
      (decide (values (s-1)+(degree s-1)≤values s ∧ triangleCap k s≤values s ∧ links s≤26) &&
        ((List.range (links s)).all (fun t => checksCut values s (degree s) t evidence) &&
          orderRow k s (degree s) (links s) (threshold s) (width s)))=true := by
    have notBase : s≠118 := by omega
    simpa only [row, ite_eq_right notBase, ite_eq_right regular, ite_eq_right (Nat.not_le.mpr lower)] using at_row s upper
  have budgets (s : Nat) (lower : base k<s) (upper : s≤order k) (regular : s≠119) :
      values (s-1)+(degree s-1)≤values s ∧ triangleCap k s≤values s ∧ links s≤26 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (above s lower upper regular)).1
  let plans (s : Nat) (lower : base k<s) (upper : s≤order k) (regular : s≠119) :
      OrderPlan k s (degree s) (links s) :=
    order_row_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (above s lower upper regular)).2).2
  have sorted (s t a b : Nat) (lower : base k<s) (upper : s≤order k) (regular : s≠119)
      (few : t<links s) (mass : a+b=s+t) (room : degree s+1≤a) (ordered : a≤b) :
      TeamC60CutCheck.Paid values s (degree s) t a b := by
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
    · exact TeamC60CutCheck.reflected (c := none) (by simpa [TeamC60CutCheck.reflects,TeamC60OldCut.reflects] using paid)
    exact TeamC60CutCheck.reflected checked
  let P : TeamC60Profile.Profile k :=
    { cap := values
      degree := degree
      links := links
      small := by
        intro s inside notBase
        have within : s≤order k := by unfold base at inside; unfold order; omega
        have regular : s≠119 := by omega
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
      exceptional118 := by
        have test := at_row 118 (by omega)
        change decide (values 118=3451)=true at test
        exact of_decide_eq_true test
      exceptional119 := by
        have test := at_row 119 endBound
        change decide (values 119=3482)=true at test
        exact of_decide_eq_true test }
  exact ⟨⟨P,plans⟩⟩

#print axioms from_rows

end Erdos556External.TeamC60Rows
