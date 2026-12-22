module
import all Even20SixFanSearch6
import all Even20SixFanH0N4
import all Even20SixFanH0N5
import all Even20SixFanH0N6
import all Even20SixFanH0N7
import all Even20SixFanH0N8
import all Even20SixFanH1N4
import all Even20SixFanH1N5
import all Even20SixFanH1N6
import all Even20SixFanH1N7
import all Even20SixFanH1N8
import all Odd33SixFanCertificate

namespace Erdos556External.Even20SixFanCertificate6
open Odd35LowPattern Odd34FanData Even20SixFan6
set_option autoImplicit false

private theorem audit (h n : Nat) (front : h=0 ∨ h=1) (lo : 4≤n) (hi : n≤8) (pair : Fin 3) :
    verify h n pair=true := by
  have choices : n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 := by omega
  rcases front with rfl|rfl <;> rcases choices with rfl|rfl|rfl|rfl|rfl
  · exact check0n4 pair
  · exact check0n5 pair
  · exact check0n6 pair
  · exact check0n7 pair
  · exact check0n8 pair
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
    Outcome (Odd29FanData.Bounds.fromShape S) := by
  let S : Shape 6 := ⟨h,loss,(ends h pair).1,(ends h pair).2,b,c⟩
  obtain ⟨_,budget,bLegal,cLegal,odd⟩ := bound
  change 11+loss.card<12+count b+count c at budget
  have bounds (tag : Option (Option (Core 6))) : 2≤count tag ∧ count tag≤4 := by
    cases tag with
    | none => decide
    | some tag => cases tag <;> decide +revert
  have bSize := bounds b
  have cSize := bounds c
  by_cases previous : 12+loss.card<12+count b+count c
  · have oldSmall : loss.card≤7 := by omega
    have oldFront : h=0 ∨ h=1 ∨ h=2 := front.elim Or.inl (fun one=>Or.inr (Or.inl one))
    have checked := Odd33SixFanCertificate.choose h loss pair b c front legal oldSmall
      ⟨oldFront,previous,bLegal,cLegal,odd⟩
    rcases checked with direct|⟨W,shape⟩
    · exact Or.inl direct
    obtain ⟨rows,carrier,walk,opened,absences,cap⟩ := shape
    exact Or.inr (Or.inl ⟨W,⟨rows,carrier,walk,opened,absences,Or.inl cap⟩,
      fun four => (by have five := cap.1; omega)⟩)
  have hitsEquality : loss.card=count b+count c := by omega
  have lo : 4≤loss.card := by omega
  obtain ⟨row,listed,eq⟩ := Odd35StockSets.covers loss.card _ loss rfl legal
  have pass := checked h loss.card pair (audit h loss.card front lo small pair) row listed
  have both := List.all_eq_true.mp (List.all_eq_true.mp pass b
    (Odd33SixFanCertificate.selectable _ _ b bLegal)) c
    (Odd33SixFanCertificate.selectable _ _ c cLegal)
  change ((!decide (newBand ⟨h,row.toFinset,(ends h pair).1,(ends h pair).2,b,c⟩)) ||
      search ⟨h,row.toFinset,(ends h pair).1,(ends h pair).2,b,c⟩)=true at both
  rw [eq] at both
  change ((!decide (newBand S)) || search S)=true at both
  have yes : newBand S := ⟨hitsEquality,bLegal,cLegal,odd⟩
  simp only [decide_eq_true yes,Bool.not_true,Bool.false_or] at both
  exact result S both

#print axioms choose
end Erdos556External.Even20SixFanCertificate6
