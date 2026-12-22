module
import all TeamC54Profile
import all C54ChargedDetourNumbers

/-! Christian Hissibini, private candidate. An order row checks
the real size of the separator, the chosen degree threshold and
the exterior connection schedule. -/
namespace Erdos556External.TeamC54Rows

open Even47Numerics C54ChargedDetourNumbers
open EvenPaidNumerics (paidCut paidCut_swap)
set_option autoImplicit false

structure Schedule (k : Nat) where
  core : TeamC54Profile.Profile k
  plans : ∀ s, base k<s → s≤order k → s≠107 → OrderPlan k s (core.degree s) (core.links s)

def firstSide (d t : Nat) : Nat := max (t+1) (d+1)

def checksCut (values : Nat → Nat) (s d t : Nat)
    (evidence : Nat→Nat→Nat→Option TeamC54CutCheck.Certificate) : Bool :=
  (List.range ((s+t)/2+1-firstSide d t)).all fun j =>
    let a := firstSide d t+j
    decide (paidCut values t a (s+t-a)≤values s) ||
      TeamC54CutCheck.reflects values s d t a (s+t-a) (evidence s t a)

def row (k : Nat) (values degree links : Nat → Nat) (threshold width : Nat → Nat → Nat)
    (evidence : Nat→Nat→Nat→Option TeamC54CutCheck.Certificate)
    (s : Nat) : Bool :=
  if s=106 then decide (values s=2782)
  else if s=107 then decide (values s=2810)
  else if s≤base k then decide (smallCap k s≤values s)
  else
    decide (values (s-1)+(degree s-1)≤values s ∧ triangleCap k s≤values s ∧ links s≤26) &&
      ((List.range (links s)).all (fun t => checksCut values s (degree s) t evidence) &&
        orderRow k s (degree s) (links s) (threshold s) (width s))

theorem from_rows (k : Nat) (exactK : k=27) (values degree links : Nat → Nat)
    (threshold width : Nat → Nat → Nat)
    (evidence : Nat→Nat→Nat→Option TeamC54CutCheck.Certificate)
    (rows : (List.range (order k+1)).all (row k values degree links threshold width evidence)=true)
    (last : 3*values (order k)<pairs (order k)) : Nonempty (Schedule k) := by
  have baseExact : base k=106 := by rw [exactK]; decide
  have endBound : 107≤order k := by rw [exactK]; decide
  have at_row (s : Nat) (inside : s≤order k) : row k values degree links threshold width evidence s=true :=
    List.all_eq_true.mp rows s (List.mem_range.mpr (by omega))
  have above (s : Nat) (lower : base k<s) (upper : s≤order k) (regular : s≠107) :
      (decide (values (s-1)+(degree s-1)≤values s ∧ triangleCap k s≤values s ∧ links s≤26) &&
        ((List.range (links s)).all (fun t => checksCut values s (degree s) t evidence) &&
          orderRow k s (degree s) (links s) (threshold s) (width s)))=true := by
    have notBase : s≠106 := by omega
    simpa only [row, ite_eq_right notBase, ite_eq_right regular, ite_eq_right (Nat.not_le.mpr lower)] using at_row s upper
  have budgets (s : Nat) (lower : base k<s) (upper : s≤order k) (regular : s≠107) :
      values (s-1)+(degree s-1)≤values s ∧ triangleCap k s≤values s ∧ links s≤26 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (above s lower upper regular)).1
  let plans (s : Nat) (lower : base k<s) (upper : s≤order k) (regular : s≠107) :
      OrderPlan k s (degree s) (links s) :=
    order_row_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (above s lower upper regular)).2).2
  have sorted (s t a b : Nat) (lower : base k<s) (upper : s≤order k) (regular : s≠107)
      (few : t<links s) (mass : a+b=s+t) (room : degree s+1≤a) (ordered : a≤b) :
      TeamC54CutCheck.Paid values s (degree s) t a b := by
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
    · exact TeamC54CutCheck.reflected (c := none) (by simpa [TeamC54CutCheck.reflects,TeamC54OldCut.reflects] using paid)
    exact TeamC54CutCheck.reflected checked
  let P : TeamC54Profile.Profile k :=
    { cap := values
      degree := degree
      links := links
      small := by
        intro s inside notBase
        have within : s≤order k := by unfold base at inside; unfold order; omega
        have regular : s≠107 := by omega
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
      exceptional106 := by
        have test := at_row 106 (by omega)
        change decide (values 106=2782)=true at test
        exact of_decide_eq_true test
      exceptional107 := by
        have test := at_row 107 endBound
        change decide (values 107=2810)=true at test
        exact of_decide_eq_true test }
  exact ⟨⟨P,plans⟩⟩

#print axioms from_rows

end Erdos556External.TeamC54Rows
