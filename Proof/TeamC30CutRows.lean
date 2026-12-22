module
import all TeamC30Profile
import all TeamC30CutTables
import all Erdos556External.FiniteBooleanRows

/-! The hereditary cut schedule is checked separately from the detour search. -/
namespace Erdos556External.TeamC30CutRows

open Even47Numerics TeamC30CutTables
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
      TeamC30CutCheck.reflects values s d t a (s+t-a) (evidence s t a)

def Bounds (s : Nat) : Prop :=
  values (s-1)+(degrees s-1)≤values s ∧
    triangleCap 15 s≤values s ∧ links s≤26 ∧ links s≤degrees s+1

instance (s : Nat) : Decidable (Bounds s) := by
  unfold Bounds
  infer_instance

def row (s : Nat) : Bool :=
  if s=58 then decide (values s=826)
  else if s=59 then decide (values s=842)
  else if s≤base 15 then decide (smallCap 15 s≤values s)
  else decide (Bounds s) && (List.range (links s)).all (checkedCut s)

def from_rows (rows : (List.range 118).all row=true)
    (last : 3*values (order 15)<pairs (order 15)) : TeamC30Profile.Profile 15 TeamC30CutCheck.Paid := by
  have atRow (s : Nat) (inside : s≤order 15) : row s=true :=
    List.all_eq_true.mp rows s (List.mem_range.mpr (by
      change s≤117 at inside
      omega))
  have above (s : Nat) (lower : base 15<s) (upper : s≤order 15) (regular : s≠59) :
      (decide (Bounds s) && (List.range (links s)).all (checkedCut s))=true := by
    have notBase : s≠58 := by change 58<s at lower;omega
    simpa only [row,ite_eq_right notBase,ite_eq_right regular,ite_eq_right (Nat.not_le.mpr lower)]
      using atRow s upper
  have budgets (s : Nat) (lower : base 15<s) (upper : s≤order 15) (regular : s≠59) : Bounds s :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (above s lower upper regular)).1
  have sorted (s t a b : Nat) (lower : base 15<s) (upper : s≤order 15) (regular : s≠59)
      (few : t<links s) (mass : a+b=s+t) (room : degrees s+1≤a) (ordered : a≤b) :
      TeamC30CutCheck.Paid values s (degrees s) t a b := by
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
    exact TeamC30CutCheck.reflected checked
  exact
    { cap := values
      degree := degrees
      links := links
      small := by
        intro s inside notBase
        have within : s≤order 15 := by change s≤58 at inside;change s≤117;omega
        have regular : s≠59 := by change s≤58 at inside;omega
        have test := atRow s within
        have paid : decide (smallCap 15 s≤values s)=true := by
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
      exceptional58 := by
        have test := atRow 58 (by decide)
        change decide (values 58=826)=true at test
        exact of_decide_eq_true test
      exceptional59 := by
        have test := atRow 59 (by decide)
        change decide (values 59=842)=true at test
        exact of_decide_eq_true test }

#print axioms from_rows
end Erdos556External.TeamC30CutRows
