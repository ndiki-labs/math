module
import all Erdos556External.Even47Numerics

/-! Christian Hissibini, private. Verify a proposed finite profile
row by row. The table producer can supply arbitrary data. The row
checks discharge every inequality in the profile used by the graph. -/
namespace Erdos556External.Even47ProfileWitness

open Even47Numerics
set_option autoImplicit false

def firstSide (s : Nat) : Nat := max 26 (quarterCeil s+7)

def cuts (values : Nat → Nat) (s : Nat) : Bool :=
  (List.range ((s+25)/2+1-firstSide s)).all fun j=>
    let i := firstSide s+j
    decide (values i+values (s+25-i)≤values s)

def row (k : Nat) (values : Nat → Nat) (s : Nat) : Bool :=
  if s≤base k then
    decide (smallCap k s≤values s) &&
      decide (0<s → values (s-1)≤values s)
  else decide (values (s-1)+quarterCeil s+5≤values s) &&
    (decide (triangleCap k s≤values s) && cuts values s)

theorem profile_from_rows (k : Nat) (values : Nat → Nat)
    (rows : (List.range (order k+1)).all (row k values)=true)
    (last : 3*values (order k)<pairs (order k)) : Nonempty (Profile k) := by
  have at_row (s : Nat) (inside : s≤order k) : row k values s=true :=
    List.all_eq_true.mp rows s (List.mem_range.mpr (by omega))
  have small (s : Nat) (fits : s≤base k) : smallCap k s≤values s := by
    have range : base k≤order k := by unfold base order;omega
    have fact := at_row s (Nat.le_trans fits range)
    unfold row at fact
    rw [ite_eq_left fits] at fact
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp fact).1
  have advance (s : Nat) (above : base k<s) (upper : s≤order k) :
      values (s-1)+quarterCeil s+5≤values s := by
    have fact := at_row s upper
    unfold row at fact
    rw [ite_eq_right (by omega : ¬s≤base k)] at fact
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp fact).1
  have next (s : Nat) (upper : s+1≤order k) : values s≤values (s+1) := by
    by_cases early : s+1≤base k
    · have fact := at_row (s+1) upper
      unfold row at fact
      rw [ite_eq_left early] at fact
      have comparison : 0<s+1 → values (s+1-1)≤values (s+1) :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp fact).2
      exact comparison (by omega)
    have comparison := advance (s+1) (by omega) upper
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) comparison)
  have monotone (s t : Nat) (le : s≤t) (upper : t≤order k) : values s≤values t := by
    induction t with
    | zero =>
      have same : s=0 := by omega
      rw [same]
      exact Nat.le_refl _
    | succ t ih =>
      by_cases same : s=t+1
      · rw [same]
        exact Nat.le_refl _
      exact Nat.le_trans (ih (by omega) (by omega)) (next t upper)
  refine ⟨⟨values,small,monotone,advance,?_,?_,last⟩⟩
  · intro s above upper
    have fact := at_row s upper
    unfold row at fact
    rw [ite_eq_right (by omega : ¬s≤base k)] at fact
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp fact).2).1
  intro s i above upper lower roof
  have fact := at_row s upper
  unfold row at fact
  rw [ite_eq_right (by omega : ¬s≤base k)] at fact
  have allCuts := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp fact).2).2
  have iLow : firstSide s≤i := lower
  unfold cuts at allCuts
  have test := List.all_eq_true.mp allCuts (i-firstSide s) (List.mem_range.mpr (by omega))
  dsimp only at test
  rw [show firstSide s+(i-firstSide s)=i by omega] at test
  exact of_decide_eq_true test

#print axioms profile_from_rows

end Erdos556External.Even47ProfileWitness
