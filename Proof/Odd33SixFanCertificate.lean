module
import all Odd33SixFanCheck0
import all Odd33SixFanCheck1

namespace Erdos556External.Odd33SixFanCertificate
open Odd35LowPattern Odd34FanData Odd34FanRule
set_option autoImplicit false

private theorem audit (h n : Nat) (allowed : h=0 ∨ h=1) (cap : n≤7)
    (pair : Fin 3) : checked h n pair=true := by
  rcases allowed with rfl|rfl
  · exact check0 n cap pair
  exact check1 n cap pair

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem choose (h : Nat) (loss : Finset (Edge 6)) (pair : Fin 3)
    (b c : Option (Option (Core 6))) (front : h=0 ∨ h=1)
    (legal : ∀ e∈loss,e∈available h) (small : loss.card≤7)
    (bound : localBound ⟨h,loss,(ends h pair).1,(ends h pair).2,b,c⟩) :
    let S : Shape 6 := ⟨h,loss,(ends h pair).1,(ends h pair).2,b,c⟩
    (∃ order,cert S order) ∨ (∃ P : Cover 6,P.valid S) := by
  obtain ⟨row,listed,eq⟩ := Odd35StockSets.covers loss.card _ loss rfl legal
  have done := List.all_eq_true.mp (audit h loss.card front small pair) row listed
  have gave := List.all_eq_true.mp (List.all_eq_true.mp done b (selectable _ _ b bound.2.2.1))
    c (selectable _ _ c bound.2.2.2.1)
  have result := found_of_check _ gave (by rwa [eq])
  rcases result with ⟨R,listed,fit⟩|⟨R,listed,fit⟩
  · have checked : (directs.all fun d=>decide d.valid)=true := by decide +kernel
    exact .inl ⟨R.route,R.realize _ (of_decide_eq_true (List.all_eq_true.mp checked R listed))
      (by simpa only [eq] using fit)⟩
  have checked : (payments.all fun d=>decide d.valid)=true := by decide +kernel
  exact .inr ⟨R.plan,R.realize _ (of_decide_eq_true (List.all_eq_true.mp checked R listed))
    (by simpa only [eq] using fit)⟩

#print axioms choose
end Erdos556External.Odd33SixFanCertificate
