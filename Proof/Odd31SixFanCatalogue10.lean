module
import all Odd31SixFanDataDirects0
import all Odd31SixFanDataDirects1
import all Odd31SixFanDataDirects2
import all Odd31SixFanDataDirects3
import all Odd31SixFanDataDirects4
import all Odd31SixFanDataDirects5
import all Odd31SixFanDataPayments0
import all Odd31SixFanDataPayments1
import all Odd31SixFanDataPayments2
import all Odd31SixFanDataPayments3
import all Odd31SixFanDataPayments4
import all Odd31SixFanDataPayments5
import all Odd31SixFanDataPayments6
import all Odd31SixFanDataPayments7
import all Odd31SixFanDataPayments8
import all Odd31SixFanDataPayments9
import all Odd31SixFanDataPayments10
import all Odd31SixFanSearch10
import all Odd31FanRule
import all Odd33SixFanCatalogue
import all Erdos556External.FiniteBooleanRows

namespace Erdos556External.Odd31SixFanCatalogue10
open Odd35LowPattern Odd34FanData Odd31FanRule
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

def directs : List (DirectRule 6) := directs0 ++ directs1 ++ directs2 ++ directs3 ++ directs4 ++ directs5

private theorem directsValid : (directs.all fun D=>decide D.valid)=true := by
  simp only [directs,List.all_append,directs0Valid,directs1Valid,directs2Valid,directs3Valid,directs4Valid,directs5Valid,Bool.and_self]

def payments : List (PayRule 6) := payments0 ++ payments1 ++ payments2 ++ payments3 ++ payments4 ++ payments5 ++ payments6 ++ payments7 ++ payments8 ++ payments9 ++ payments10

private theorem paymentsValid : (payments.all fun D=>decide D.valid)=true := by
  simp only [payments,List.all_append,payments0Valid,payments1Valid,payments2Valid,payments3Valid,payments4Valid,payments5Valid,payments6Valid,payments7Valid,payments8Valid,payments9Valid,payments10Valid,Bool.and_self]

private theorem directsSame : directsSearch=directs := rfl
private theorem paymentsSame : paymentsSearch=payments := rfl

private theorem resultForKey (S : Shape 6) (key : Nat)
    (hit : (match (if key=0 then (.inl none : Sum (Option (DirectRule 6)) (Option (PayRule 6)))
      else if key≤directsSearch.length then .inl directsSearch[key-1]?
      else .inr paymentsSearch[key-directsSearch.length-1]?) with
    | .inl (some D) => decide (fits S D.need)
    | .inr (some D) => decide (D.usable S)
    | _ => false)=true) :
    (∃ order,cert S order) ∨ (∃ W : Cover 6,Odd31FanData.Valid S W) := by
  by_cases zero : key=0
  · rw [ite_eq_left zero] at hit
    contradiction
  rw [ite_eq_right zero] at hit
  by_cases direct : key≤directsSearch.length
  · rw [ite_eq_left direct] at hit
    cases eq : directsSearch[key-1]? with
    | none =>
      rw [eq] at hit
      contradiction
    | some D =>
      rw [eq] at hit
      have use : fits S D.need := of_decide_eq_true hit
      have listed := List.mem_of_getElem? eq
      rw [directsSame] at listed
      exact .inl ⟨D.route,D.realize S (of_decide_eq_true (List.all_eq_true.mp directsValid D listed)) use⟩
  rw [ite_eq_right direct] at hit
  cases eq : paymentsSearch[key-directsSearch.length-1]? with
  | none =>
    rw [eq] at hit
    contradiction
  | some D =>
    rw [eq] at hit
    have use : D.usable S := of_decide_eq_true hit
    have listed := List.mem_of_getElem? eq
    rw [paymentsSame] at listed
    exact .inr ⟨D.plan,D.realize S (of_decide_eq_true (List.all_eq_true.mp paymentsValid D listed)) use⟩

theorem result (S : Shape 6) (hit : search S=true) :
    (∃ order,cert S order) ∨ (∃ W : Cover 6,Odd31FanData.Valid S W) :=
  resultForKey S (findCode (shapeCode S)) hit

end Erdos556External.Odd31SixFanCatalogue10
