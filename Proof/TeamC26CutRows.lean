module
import all TeamC26Profile
import all TeamC26CutTables
import all C26ProfileTables
import all Erdos556External.FiniteBooleanRows

/-! The hereditary cut schedule is checked separately from the detour search. -/
namespace Erdos556External.TeamC26CutRows

open Even47Numerics TeamC26CutTables
local notation "values" => C26ProfileTables.cap
local notation "degrees" => C26ProfileTables.degree
local notation "linkCap" => C26ProfileTables.links
open EvenPaidNumerics (paidCut)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def firstSide (d t : Nat) : Nat := max (t+1) (d+1)

def checkedCut (s t : Nat) : Bool :=
  let d := degrees s
  (List.range ((s+t)/2+1-firstSide d t)).all fun j =>
    let a := firstSide d t+j
    decide (paidCut values t a (s+t-a)≤values s) ||
      TeamC26CutCheck.reflects values s d t a (s+t-a) (evidence s t a)

def Bounds (s : Nat) : Prop :=
  values (s-1)+(degrees s-1)≤values s ∧
    triangleCap 13 s≤values s ∧ linkCap s≤26 ∧ linkCap s≤degrees s+1

instance (s : Nat) : Decidable (Bounds s) := by
  unfold Bounds
  infer_instance

def row (s : Nat) : Bool :=
  if s=50 then decide (values s=612)
  else if s=51 then decide (values s=626)
  else if s≤base 13 then decide (smallCap 13 s≤values s)
  else decide (Bounds s) && (List.range (linkCap s)).all (checkedCut s)

def from_rows (rows : ∀ s : Fin 102, row s.val=true)
    (last : 3*values (order 13)<pairs (order 13)) : TeamC26Profile.Profile 13 TeamC26CutCheck.Paid := by
  have atRow (s : Nat) (inside : s≤order 13) : row s=true :=
    rows ⟨s,by change s≤101 at inside; omega⟩
  have above (s : Nat) (lower : base 13<s) (upper : s≤order 13) (regular : s≠51) :
      (decide (Bounds s) && (List.range (linkCap s)).all (checkedCut s))=true := by
    have notBase : s≠50 := by change 50<s at lower;omega
    simpa only [row,ite_eq_right notBase,ite_eq_right regular,ite_eq_right (Nat.not_le.mpr lower)]
      using atRow s upper
  have budgets (s : Nat) (lower : base 13<s) (upper : s≤order 13) (regular : s≠51) : Bounds s :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (above s lower upper regular)).1
  have sorted (s t a b : Nat) (lower : base 13<s) (upper : s≤order 13) (regular : s≠51)
      (few : t<linkCap s) (mass : a+b=s+t) (room : degrees s+1≤a) (ordered : a≤b) :
      TeamC26CutCheck.Paid values s (degrees s) t a b := by
    have allCuts := (Bool.and_eq_true_iff.mp (above s lower upper regular)).2
    have testCut := List.all_eq_true.mp allCuts t (List.mem_range.mpr few)
    have linksBound := (budgets s lower upper regular).2.2.2
    have startBound : firstSide (degrees s) t≤a := by
      unfold firstSide
      exact Nat.max_le.mpr ⟨by omega,room⟩
    have endBound : a≤(s+t)/2 := by omega
    unfold checkedCut at testCut
    have test := List.all_eq_true.mp testCut (a-firstSide (degrees s) t)
      (List.mem_range.mpr (by omega))
    dsimp only at test
    rw [show firstSide (degrees s) t+(a-firstSide (degrees s) t)=a by omega,
      show s+t-a=b by omega] at test
    rcases Bool.or_eq_true_iff.mp test with direct|checked
    · exact Or.inl (Or.inl (of_decide_eq_true direct))
    exact TeamC26CutCheck.reflected checked
  exact
    { cap := values
      degree := degrees
      links := C26ProfileTables.links
      small := by
        intro s inside notBase
        have within : s≤order 13 := by change s≤50 at inside;change s≤101;omega
        have regular : s≠51 := by change s≤50 at inside;omega
        have test := atRow s within
        have paid : decide (smallCap 13 s≤values s)=true := by
          simpa only [row,ite_eq_right notBase,ite_eq_right regular,ite_eq_left inside] using test
        exact of_decide_eq_true paid
      step := fun s lower upper regular => (budgets s lower upper regular).1
      triangle := fun s lower upper regular => (budgets s lower upper regular).2.1
      linksBound := fun s lower upper regular => (budgets s lower upper regular).2.2.1
      cut := by
        intro s t a b lower upper regular few mass left right
        by_cases ordered : a≤b
        · exact sorted s t a b lower upper regular few mass left ordered
        exact (sorted s t b a lower upper regular few (by omega) right (by omega)).swap
      terminal := last
      exceptional50 := by
        have test := atRow 50 (by decide)
        change decide (values 50=612)=true at test
        exact of_decide_eq_true test
      exceptional51 := by
        have test := atRow 51 (by decide)
        change decide (values 51=626)=true at test
        exact of_decide_eq_true test }

#print axioms from_rows
end Erdos556External.TeamC26CutRows
