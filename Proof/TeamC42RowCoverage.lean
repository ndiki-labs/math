module
import all TeamC42Rows

namespace Erdos556External.TeamC42RowCoverage

open TeamC42Rows
open EvenPaidNumerics (paidCut)
set_option autoImplicit false

theorem checksCut_of_exceptions (values : Nat→Nat) (s d t : Nat)
    (evidence : Nat→Nat→Nat→Option TeamC42CutCheck.Certificate)
    (exceptions : List Nat)
    (coverage : (List.range ((s+t)/2+1-firstSide d t)).all (fun j=>
      let a := firstSide d t+j
      exceptions.contains a || decide (paidCut values t a (s+t-a)≤values s))=true)
    (paid : ∀ a∈exceptions,
      TeamC42CutCheck.reflects values s d t a (s+t-a) (evidence s t a)=true) :
    checksCut values s d t evidence=true := by
  apply List.all_eq_true.mpr
  intro j hj
  have choice := Bool.or_eq_true_iff.mp (List.all_eq_true.mp coverage j hj)
  rcases choice with special|ordinary
  · exact Bool.or_eq_true_iff.mpr (Or.inr (paid _ (List.contains_iff_mem.mp special)))
  exact Bool.or_eq_true_iff.mpr (Or.inl ordinary)

#print axioms checksCut_of_exceptions
end Erdos556External.TeamC42RowCoverage
