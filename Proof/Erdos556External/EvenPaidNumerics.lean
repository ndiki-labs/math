module
import all Erdos556External.Even47Numerics
import all Erdos556External.SeparatorCreditArithmetic

/-! Christian Hissibini, private candidate. A hereditary profile
with an explicit order for the actual separator. The larger credit
from either side may be deducted once. -/
namespace Erdos556External.EvenPaidNumerics

open Even47Numerics SeparatorCreditArithmetic
set_option autoImplicit false

def paidCut (cap : Nat → Nat) (t a b : Nat) : Nat :=
  cap a+cap b-max (credit (pairs t) (pairs a) (cap a))
    (credit (pairs t) (pairs b) (cap b))

theorem paidCut_swap (cap : Nat → Nat) (t a b : Nat) :
    paidCut cap t a b=paidCut cap t b a := by
  unfold paidCut
  rw [Nat.add_comm (cap a) (cap b), Nat.max_comm]

def degreeFloor (s : Nat) : Nat := max (quarterCeil s+6) 48

theorem ordinary_floor {k s : Nat} (large : 42≤k) (inside : base k<s) :
    degreeFloor s=quarterCeil s+6 := by
  unfold degreeFloor
  apply Nat.max_eq_left
  unfold base at inside
  unfold quarterCeil
  omega

structure Profile (k : Nat) where
  cap : Nat → Nat
  small : ∀ s, s≤base k → smallCap k s≤cap s
  step : ∀ s, base k<s → s≤order k → cap (s-1)+(degreeFloor s-1)≤cap s
  triangle : ∀ s, base k<s → s≤order k → triangleCap k s≤cap s
  cut : ∀ s t a b, base k<s → s≤order k → t≤25 → a+b=s+t →
    quarterCeil s+7≤a → quarterCeil s+7≤b → paidCut cap t a b≤cap s
  terminal : 3*cap (order k)<pairs (order k)

def Profile.of_unpaid {k : Nat} (large : 47≤k) (P : Even47Numerics.Profile k) : Profile k :=
  { cap := P.cap
    small := P.small
    step := by
      intro s lower upper
      rw [ordinary_floor (by omega : 42≤k) lower]
      have previous := P.step s lower upper
      omega
    triangle := P.triangle
    cut := by
      intro s t a b lower upper few mass left right
      exact Nat.le_trans (Nat.sub_le _ _) (P.short_cut large lower upper few mass left right)
    terminal := P.terminal }

def firstSide (s t : Nat) : Nat := max (t+1) (quarterCeil s+7)

def checksCut (values : Nat → Nat) (s t : Nat) : Bool :=
  (List.range ((s+t)/2+1-firstSide s t)).all fun j =>
    let a := firstSide s t+j
    decide (paidCut values t a (s+t-a)≤values s)

def row (k : Nat) (values : Nat → Nat) (s : Nat) : Bool :=
  if s≤base k then decide (smallCap k s≤values s)
  else decide (values (s-1)+(degreeFloor s-1)≤values s) &&
    (decide (triangleCap k s≤values s) && (List.range 26).all (checksCut values s))

theorem profile_from_rows (k : Nat) (large : 41≤k) (values : Nat → Nat)
    (rows : (List.range (order k+1)).all (row k values)=true)
    (last : 3*values (order k)<pairs (order k)) : Nonempty (Profile k) := by
  have at_row (s : Nat) (inside : s≤order k) : row k values s=true :=
    List.all_eq_true.mp rows s (List.mem_range.mpr (by omega))
  have above (s : Nat) (lower : base k<s) (upper : s≤order k) :
      (decide (values (s-1)+(degreeFloor s-1)≤values s) &&
        (decide (triangleCap k s≤values s) && (List.range 26).all (checksCut values s)))=true := by
    simpa only [row, ite_eq_right (Nat.not_le.mpr lower)] using at_row s upper
  have sorted (s t a b : Nat) (lower : base k<s) (upper : s≤order k)
      (few : t≤25) (mass : a+b=s+t) (room : quarterCeil s+7≤a)
      (ordered : a≤b) : paidCut values t a b≤values s := by
    have allCuts := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (above s lower upper)).2).2
    have cut := List.all_eq_true.mp allCuts t (List.mem_range.mpr (by omega))
    have startBound : firstSide s t≤a := by
      unfold firstSide
      apply Nat.max_le.mpr
      refine ⟨?_, room⟩
      unfold base at lower
      unfold quarterCeil at room
      omega
    have to : a≤(s+t)/2 := by omega
    unfold checksCut at cut
    have test := List.all_eq_true.mp cut (a-firstSide s t) (List.mem_range.mpr (by omega))
    dsimp only at test
    rw [show firstSide s t+(a-firstSide s t)=a by omega, show s+t-a=b by omega] at test
    exact of_decide_eq_true test
  refine ⟨⟨values, ?_, ?_, ?_, ?_, last⟩⟩
  · intro s inside
    have within : s≤order k := by unfold base at inside; unfold order; omega
    exact of_decide_eq_true (by simpa only [row, ite_eq_left inside] using at_row s within)
  · intro s lower upper
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (above s lower upper)).1
  · intro s lower upper
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (above s lower upper)).2).1
  intro s t a b lower upper few mass left right
  by_cases ordered : a≤b
  · exact sorted s t a b lower upper few mass left ordered
  rw [paidCut_swap]
  exact sorted s t b a lower upper few (by omega) right (by omega)

#print axioms Profile.of_unpaid
#print axioms profile_from_rows

end Erdos556External.EvenPaidNumerics
