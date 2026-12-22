module
import all C34FiveHeavyH0
import all C34FiveHeavyH1
import all C34FiveHeavyH2

namespace Erdos556External.C34FiveHeavyCertificate
open Odd35LowPattern Odd34FanData C34FiveHeavySearch
set_option autoImplicit false

private theorem audit (h n : Nat) (front : h≤2) (hi : n≤6) (pair : Fin 3) :
    verify h n pair=true := by
  have choices : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 := by omega
  have groups : h=0 ∨ h=1 ∨ h=2 := by omega
  rcases groups with rfl|rfl|rfl <;> rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check0n0 pair
  · exact check0n1 pair
  · exact check0n2 pair
  · exact check0n3 pair
  · exact check0n4 pair
  · exact check0n5 pair
  · exact check0n6 pair
  · exact check1n0 pair
  · exact check1n1 pair
  · exact check1n2 pair
  · exact check1n3 pair
  · exact check1n4 pair
  · exact check1n5 pair
  · exact check1n6 pair
  · exact check2n0 pair
  · exact check2n1 pair
  · exact check2n2 pair
  · exact check2n3 pair
  · exact check2n4 pair
  · exact check2n5 pair
  · exact check2n6 pair
theorem choose (h : Nat) (loss : Finset (Edge 5)) (pair : Fin 3)
    (b c : Option (Option (Core 5))) (front : h≤2)
    (legal : ∀ e∈loss,e∈available h) (small : loss.card≤6)
    (bound : localBound ⟨h,loss,(ends h pair).1,(ends h pair).2,b,c⟩) :
    let S : Shape 5 := ⟨h,loss,(ends h pair).1,(ends h pair).2,b,c⟩
    ∃ plan : Even20FanTree.Plan 5,C34StrongFanTree.check (Odd29FanData.Bounds.fromShape S) plan=true := by
  let S : Shape 5 := ⟨h,loss,(ends h pair).1,(ends h pair).2,b,c⟩
  obtain ⟨_,budget,bLegal,cLegal⟩ := bound
  change 9+loss.card<10+count b+count c at budget
  have hits : loss.card≤count b+count c := by omega
  obtain ⟨row,listed,eq⟩ := Odd35StockSets.covers loss.card _ loss rfl legal
  have pass := checked h loss.card pair (audit h loss.card front small pair) row listed
  have both := List.all_eq_true.mp (List.all_eq_true.mp pass b
    (selectable _ _ b bLegal)) c
    (selectable _ _ c cLegal)
  change ((!decide (newBand ⟨h,row.toFinset,(ends h pair).1,(ends h pair).2,b,c⟩)) ||
      search ⟨h,row.toFinset,(ends h pair).1,(ends h pair).2,b,c⟩)=true at both
  rw [eq] at both
  change ((!decide (newBand S)) || search S)=true at both
  have yes : newBand S := ⟨hits,bLegal,cLegal⟩
  simp only [decide_eq_true yes,Bool.not_true,Bool.false_or] at both
  exact result S both

#print axioms choose
end Erdos556External.C34FiveHeavyCertificate
