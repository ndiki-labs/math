module
import all TeamC44Profile
import all C44CyclicOrderNumbers

/-! Christian Hissibini, private candidate. An order row checks
the real size of the separator, the chosen degree threshold and
the exterior connection schedule. -/
namespace Erdos556External.TeamC44Rows

open Even47Numerics C44CyclicOrderNumbers
open EvenPaidNumerics (paidCut paidCut_swap)
set_option autoImplicit false

structure Schedule (k : Nat) where
  core : TeamC44Profile.Profile k
  plans : ∀ s, base k<s → s≤order k → s≠87 → OrderPlan s (core.degree s) (core.links s)

def firstSide (d t : Nat) : Nat := max (t+1) (d+1)

def checksCut (values : Nat → Nat) (s d t : Nat)
    (evidence : Nat→Nat→Nat→Option TeamC44CutCheck.Certificate) : Bool :=
  (List.range ((s+t)/2+1-firstSide d t)).all fun j =>
    let a := firstSide d t+j
    decide (paidCut values t a (s+t-a)≤values s) ||
      TeamC44CutCheck.reflects values s d t a (s+t-a) (evidence s t a)

def row (k : Nat) (values degree links : Nat → Nat) (threshold width : Nat → Nat → Nat)
    (evidence : Nat→Nat→Nat→Option TeamC44CutCheck.Certificate)
    (s : Nat) : Bool :=
  if s=86 then decide (values s=1827)
  else if s=87 then decide (values s=1850)
  else if s≤base k then decide (smallCap k s≤values s)
  else
    decide (values (s-1)+(degree s-1)≤values s ∧ triangleCap k s≤values s ∧ links s≤26) &&
      ((List.range (links s)).all (fun t => checksCut values s (degree s) t evidence) &&
        orderRow s (degree s) (links s) (threshold s) (width s))

theorem from_rows (k : Nat) (exactK : k=22) (values degree links : Nat → Nat)
    (threshold width : Nat → Nat → Nat)
    (evidence : Nat→Nat→Nat→Option TeamC44CutCheck.Certificate)
    (rows : (List.range (order k+1)).all (row k values degree links threshold width evidence)=true)
    (last : 3*values (order k)<pairs (order k)) : Nonempty (Schedule k) := by
  have baseExact : base k=86 := by rw [exactK]; decide
  have endBound : 87≤order k := by rw [exactK]; decide
  have at_row (s : Nat) (inside : s≤order k) : row k values degree links threshold width evidence s=true :=
    List.all_eq_true.mp rows s (List.mem_range.mpr (by omega))
  have above (s : Nat) (lower : base k<s) (upper : s≤order k) (regular : s≠87) :
      (decide (values (s-1)+(degree s-1)≤values s ∧ triangleCap k s≤values s ∧ links s≤26) &&
        ((List.range (links s)).all (fun t => checksCut values s (degree s) t evidence) &&
          orderRow s (degree s) (links s) (threshold s) (width s)))=true := by
    have notBase : s≠86 := by omega
    simpa only [row, ite_eq_right notBase, ite_eq_right regular, ite_eq_right (Nat.not_le.mpr lower)] using at_row s upper
  have budgets (s : Nat) (lower : base k<s) (upper : s≤order k) (regular : s≠87) :
      values (s-1)+(degree s-1)≤values s ∧ triangleCap k s≤values s ∧ links s≤26 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (above s lower upper regular)).1
  let plans (s : Nat) (lower : base k<s) (upper : s≤order k) (regular : s≠87) :
      OrderPlan s (degree s) (links s) :=
    order_row_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (above s lower upper regular)).2).2
  have sorted (s t a b : Nat) (lower : base k<s) (upper : s≤order k) (regular : s≠87)
      (few : t<links s) (mass : a+b=s+t) (room : degree s+1≤a) (ordered : a≤b) :
      TeamC44CutCheck.Paid values s (degree s) t a b := by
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
    · exact TeamC44CutCheck.reflected (c := none) (by simpa [TeamC44CutCheck.reflects,TeamC44OldCut.reflects] using paid)
    exact TeamC44CutCheck.reflected checked
  let P : TeamC44Profile.Profile k :=
    { cap := values
      degree := degree
      links := links
      small := by
        intro s inside notBase
        have within : s≤order k := by unfold base at inside; unfold order; omega
        have regular : s≠87 := by omega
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
      exceptional86 := by
        have test := at_row 86 (by omega)
        change decide (values 86=1827)=true at test
        exact of_decide_eq_true test
      exceptional87 := by
        have test := at_row 87 endBound
        change decide (values 87=1850)=true at test
        exact of_decide_eq_true test }
  exact ⟨⟨P,plans⟩⟩

#print axioms from_rows

end Erdos556External.TeamC44Rows
