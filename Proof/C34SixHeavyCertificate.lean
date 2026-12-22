module
import all C34SixHeavySearch
import all C34SixHeavyH0N4
import all C34SixHeavyLow
import all C34SixHeavyHigh
import all C34SixHeavyH0Middle
import all C34SixHeavyH1Middle
import all Odd33SixFanCertificate

namespace Erdos556External.C34SixHeavyCertificate
open Odd35LowPattern Odd34FanData C34SixHeavySearch
set_option autoImplicit false

private theorem audit (h n : Nat) (front : h=0 ∨ h=1) (hi : n≤8) (pair : Fin 3) :
    verify h n pair=true := by
  have choices : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 := by omega
  rcases front with rfl|rfl <;> rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check0n0 pair
  · exact check0n1 pair
  · exact check0n2 pair
  · exact check0n3 pair
  · exact check0n4 pair
  · exact check0n5 pair
  · exact check0n6 pair
  · exact check0n7 pair
  · exact check0n8 pair
  · exact check1n0 pair
  · exact check1n1 pair
  · exact check1n2 pair
  · exact check1n3 pair
  · exact check1n4 pair
  · exact check1n5 pair
  · exact check1n6 pair
  · exact check1n7 pair
  · exact check1n8 pair
theorem choose (h : Nat) (loss : Finset (Edge 6)) (pair : Fin 3)
    (b c : Option (Option (Core 6))) (front : h=0 ∨ h=1)
    (legal : ∀ e∈loss,e∈available h) (small : loss.card≤8)
    (bound : localBound ⟨h,loss,(ends h pair).1,(ends h pair).2,b,c⟩) :
    let S : Shape 6 := ⟨h,loss,(ends h pair).1,(ends h pair).2,b,c⟩
    ∃ plan : Even20FanTree.Plan 6,C34StrongFanTree.check (Odd29FanData.Bounds.fromShape S) plan=true := by
  let S : Shape 6 := ⟨h,loss,(ends h pair).1,(ends h pair).2,b,c⟩
  obtain ⟨_,budget,bLegal,cLegal,odd⟩ := bound
  change 10+loss.card<12+count b+count c at budget
  have hits : loss.card≤count b+count c+1 := by omega
  obtain ⟨row,listed,eq⟩ := Odd35StockSets.covers loss.card _ loss rfl legal
  have pass := checked h loss.card pair (audit h loss.card front small pair) row listed
  have both := List.all_eq_true.mp (List.all_eq_true.mp pass b
    (Odd33SixFanCertificate.selectable _ _ b bLegal)) c
    (Odd33SixFanCertificate.selectable _ _ c cLegal)
  change ((!decide (newBand ⟨h,row.toFinset,(ends h pair).1,(ends h pair).2,b,c⟩)) ||
      search ⟨h,row.toFinset,(ends h pair).1,(ends h pair).2,b,c⟩)=true at both
  rw [eq] at both
  change ((!decide (newBand S)) || search S)=true at both
  have yes : newBand S := ⟨hits,bLegal,cLegal,odd⟩
  simp only [decide_eq_true yes,Bool.not_true,Bool.false_or] at both
  exact result S both

#print axioms choose
end Erdos556External.C34SixHeavyCertificate
