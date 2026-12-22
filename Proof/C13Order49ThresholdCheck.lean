module
public meta import Lean.PrivateName
import all C13Order48PairNumbers

/-! Christian Hissibini, private. Check a proposed uniform upper bound
on the actual two-pentagon attachments under a joint defect budget. -/
namespace Erdos556External.C13Order49ThresholdCheck

open C13Order48PairNumbers (Parameters valid spent lastIndex)
open C13Order48ThresholdContact (capTwo)
set_option autoImplicit false
set_option maxHeartbeats 0

macro "threshold48%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order48PairNumbers name.getId))

def verify (a b d k : Nat) (Q : Parameters) (upper : Nat) : Bool :=
  decide (valid a b k Q) &&
    (List.range (min a (d/(Q.h+1))+1)).all (fun p=>
      (List.range (min b (d/(Q.l+1))+1)).all (fun q=>
        (List.range (min p (d/(b-Q.u+1))+1)).all (fun r=>
          let s := lastIndex a b d Q p q r
          decide (spent a b Q p q r s≤d → capTwo a b Q.h Q.l Q.u Q.v p q r s k≤upper))))

theorem parameters (a b d k : Nat) (Q : Parameters) (upper : Nat)
    (checked : verify a b d k Q upper=true) : valid a b k Q :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp checked).1

theorem bound (a b d k : Nat) (Q : Parameters) (upper p q r s : Nat)
    (checked : verify a b d k Q upper=true) (pFit : p≤a) (qFit : q≤b) (rFit : r≤p) (sFit : s≤q)
    (paid : spent a b Q p q r s≤d) :
    capTwo a b Q.h Q.l Q.u Q.v p q r s k≤upper := by
  have shape := parameters a b d k Q upper checked
  have costs := max_le_iff.mp (max_le_iff.mp paid).1
  have ⟨hp,hr⟩ := (threshold48% Erdos556External.C13Order48PairNumbers.floor)
    b Q.h Q.u p r d shape.2.2.1 shape.2.2.2.1 rFit costs.1
  have ⟨hq,_⟩ := (threshold48% Erdos556External.C13Order48PairNumbers.floor)
    a Q.l Q.v q s d shape.2.2.2.2.1 shape.2.2.2.2.2.1 sFit costs.2
  have P := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 p
    (List.mem_range.mpr (by change p<min a (d/(Q.h+1))+1;omega))
  have Q' := List.all_eq_true.mp P q (List.mem_range.mpr (by change q<min b (d/(Q.l+1))+1;omega))
  have R := List.all_eq_true.mp Q' r (List.mem_range.mpr (by change r<min p (d/(b-Q.u+1))+1;omega))
  have ⟨up,stillPaid⟩ := (threshold48% Erdos556External.C13Order48PairNumbers.last_index) a b d p q r s Q sFit paid
  have result := (of_decide_eq_true R : _ → _) stillPaid
  exact ((threshold48% Erdos556External.C13Order48PairNumbers.cap_mono)
    a b Q.h Q.l Q.u Q.v p q r s _ k up).trans result

#print axioms bound
end Erdos556External.C13Order49ThresholdCheck

