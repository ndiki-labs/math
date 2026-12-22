module
import all C13Order49UsableAccount

/-! The finite table ranges over four counts of exceptional rows.
Each checked implication follows from the two one-shore payments and
their shared rectangle bound. -/
namespace Erdos556External.C13Order49UsableNumbers

open C13Order49UsableAccount (payment shoreCap)
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

def paid (l z r t u v w e : Nat) : Nat :=
  max (max (payment l z u v) (payment r t w e))
    (payment l z u v+payment r t w e-u*w)

private def row (D l z r t cap u : Nat) : Bool :=
  (List.range (min u 9+1)).all fun v =>
    (List.range 21).all fun w =>
      (List.range (min w 9+1)).all fun e =>
        decide (paid l z r t u v w e≤D → shoreCap 19 u v+shoreCap 20 w e≤cap)

private def checked (D l z r t cap : Nat) : Bool :=
  (List.range 20).all (row D l z r t cap)

private theorem row_of (D l z r t cap u v w e : Nat) (check : checked D l z r t cap=true)
    (uFit : u≤19) (wFit : w≤20) (vu : v≤u) (ew : e≤w) (vFit : v≤9) (eFit : e≤9)
    (cost : paid l z r t u v w e≤D) : shoreCap 19 u v+shoreCap 20 w e≤cap := by
  have haveU := List.all_eq_true.mp check u (List.mem_range.mpr (by omega))
  have haveV := List.all_eq_true.mp haveU v (List.mem_range.mpr (by omega))
  have haveW := List.all_eq_true.mp haveV w (List.mem_range.mpr (by omega))
  have haveE := List.all_eq_true.mp haveW e (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true haveE : _ → _) cost

private theorem lower_ok : checked 105 10 11 9 10 90=true := by decide +kernel
private theorem upper_ok : checked 111 9 10 8 9 100=true := by decide +kernel

theorem lower (u v w e : Nat) (uFit : u≤19) (wFit : w≤20)
    (vu : v≤u) (ew : e≤w) (vFit : v≤9) (eFit : e≤9) (cost : paid 10 11 9 10 u v w e≤105) :
    shoreCap 19 u v+shoreCap 20 w e≤90 :=
  row_of 105 10 11 9 10 90 u v w e lower_ok uFit wFit vu ew vFit eFit cost

theorem upper (u v w e : Nat) (uFit : u≤19) (wFit : w≤20)
    (vu : v≤u) (ew : e≤w) (vFit : v≤9) (eFit : e≤9) (cost : paid 9 10 8 9 u v w e≤111) :
    shoreCap 19 u v+shoreCap 20 w e≤100 :=
  row_of 111 9 10 8 9 100 u v w e upper_ok uFit wFit vu ew vFit eFit cost

#print axioms lower
#print axioms upper
end Erdos556External.C13Order49UsableNumbers
