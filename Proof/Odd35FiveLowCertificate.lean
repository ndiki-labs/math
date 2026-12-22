module
import all Odd35LowData

namespace Erdos556External.Odd35FiveLowCertificate
open Odd35LowPattern Odd35LowData Odd35LocalRoute
set_option autoImplicit false

private def directCatalog : List (List (Label 5)) := [
  [0, 1, 2, 4, 3, 7, 5],
  [0, 7, 2, 1, 3, 4, 5],
  [0, 2, 1, 7, 3, 4, 5],
  [0, 1, 2, 7, 4, 3, 5],
  [0, 1, 4, 3, 2, 7, 5],
  [0, 7, 3, 2, 1, 4, 5],
  [0, 4, 1, 2, 3, 7, 5],
  [0, 7, 2, 3, 4, 1, 5],
  [0, 1, 2, 4, 3, 6, 5],
  [0, 6, 2, 1, 3, 4, 5],
  [0, 6, 3, 2, 1, 7, 5],
  [0, 7, 4, 3, 2, 6, 5],
  [0, 4, 3, 2, 1, 6, 5],
  [0, 6, 4, 3, 2, 1, 5],
  [0, 2, 3, 1, 7, 4, 5]
]

private def paidCatalog : List (Shape 5 × Cover 5) := [
  (⟨0, {(0,2),(2,4)}, 1, 3, some 5, some 5⟩, ⟨[0, 1, 2, 4], [0, 1, 2, 3, 4], [((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,2),[some 0,none,some 2,some 1,some 3,some 4,some 5]),((0,4),[some 0,none,some 4,some 1,some 3,some 2,some 5]),((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 2,some 5]),((2,4),[some 0,some 1,some 3,some 2,none,some 4,some 5])], [((0,4),[0, 4, 1, 2, 3, 6, 5])]⟩),
  (⟨0, {(1,3),(1,4)}, 0, 2, some 5, some 5⟩, ⟨[0, 1, 3, 4, 6], [1, 0, 6, 2, 3, 4], [((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,3),[some 0,none,some 3,some 4,some 2,some 1,some 5]),((0,4),[some 0,none,some 4,some 3,some 2,some 1,some 5]),((0,6),[some 0,none,some 6,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 2,some 6,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 4,some 5]),((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 5]),((4,6),[some 0,some 1,some 2,some 4,none,some 6,some 5])], []⟩),
  (⟨0, {(1,3),(1,5)}, 0, 2, some 4, some 4⟩, ⟨[0, 1, 6, 7], [1, 0, 6, 2, 7], [((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,6),[some 0,none,some 6,some 2,some 1,some 4,some 5]),((0,7),[some 0,none,some 7,some 2,some 1,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 4,some 5]),((6,7),[some 0,some 2,some 6,none,some 7,some 4,some 5])], [((6,7),[0, 1, 2, 6, 7, 4, 5])]⟩),
  (⟨0, {(1,4),(2,4)}, 0, 3, some 5, some 5⟩, ⟨[0, 1, 2, 4, 6], [1, 2, 0, 6, 3, 4], [((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,2),[some 0,none,some 2,some 1,some 3,some 4,some 5]),((0,4),[some 0,none,some 4,some 3,some 1,some 2,some 5]),((0,6),[some 0,none,some 6,some 3,some 1,some 2,some 5]),((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 2,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 2,some 5]),((2,4),[some 0,some 1,some 3,some 2,none,some 4,some 5]),((2,6),[some 0,some 1,some 3,some 2,none,some 6,some 5]),((4,6),[some 0,some 1,some 3,some 4,none,some 6,some 5])], []⟩),
  (⟨1, {(0,2),(2,4)}, 1, 3, some 5, some 5⟩, ⟨[0, 1, 2, 4], [0, 1, 2, 3, 4], [((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,2),[some 0,none,some 2,some 1,some 3,some 4,some 5]),((0,4),[some 0,none,some 4,some 3,some 1,some 2,some 5]),((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 2,some 5]),((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 5])], [((0,4),[0, 4, 3, 2, 1, 6, 5])]⟩),
  (⟨1, {(1,3),(3,5)}, 2, 4, some 0, some 0⟩, ⟨[0, 3, 6, 7], [3, 0, 6, 2, 7], [((0,3),[some 0,none,some 3,some 2,some 6,some 4,some 5]),((0,6),[some 0,none,some 6,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 2,some 3,none,some 7,some 4,some 5]),((6,7),[some 0,some 2,some 6,none,some 7,some 4,some 5])], [((6,7),[0, 1, 2, 6, 7, 4, 5])]⟩),
  (⟨2, {(0,4),(2,4)}, 3, 5, some 1, some 1⟩, ⟨[0, 1, 2, 4], [0, 1, 2, 3, 4], [((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,2),[some 0,none,some 2,some 1,some 3,some 4,some 5]),((0,4),[some 0,none,some 4,some 1,some 2,some 3,some 5]),((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 6,some 5]),((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 5])], [((0,2),[0, 2, 1, 4, 3, 6, 5])]⟩),
  (⟨2, {(1,3),(1,4)}, 2, 5, some 0, some 0⟩, ⟨[0, 1, 3, 4, 6], [1, 0, 3, 4, 2, 6], [((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,3),[some 0,none,some 3,some 4,some 2,some 6,some 5]),((0,4),[some 0,none,some 4,some 3,some 2,some 6,some 5]),((0,6),[some 0,none,some 6,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 2,some 3,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 5]),((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 5]),((4,6),[some 0,some 1,some 2,some 4,none,some 6,some 5])], []⟩),
  (⟨2, {(1,3),(3,5)}, 2, 4, some 0, some 0⟩, ⟨[0, 3, 6, 7], [3, 0, 6, 2, 7], [((0,3),[some 0,none,some 3,some 2,some 1,some 4,some 5]),((0,6),[some 0,none,some 6,some 2,some 1,some 4,some 5]),((0,7),[some 0,none,some 7,some 2,some 1,some 4,some 5]),((3,6),[some 0,some 3,none,some 6,some 2,some 4,some 5]),((3,7),[some 0,some 3,none,some 7,some 2,some 4,some 5]),((6,7),[some 0,some 6,none,some 7,some 2,some 4,some 5])], [((6,7),[0, 1, 2, 6, 7, 4, 5])]⟩),
  (⟨2, {(1,4),(2,4)}, 3, 5, some 0, some 0⟩, ⟨[1, 2, 4, 5, 6], [1, 2, 3, 4, 5, 6], [((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 6,some 5]),((1,5),[some 0,some 4,some 3,some 2,some 1,none,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 5]),((2,5),[some 0,some 4,some 3,some 1,some 2,none,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5]),((4,6),[some 0,some 1,some 3,some 4,none,some 6,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 6,none,some 5])], []⟩)
]


def localBound (S : Shape 5) : Prop :=
  (S.h=0 ∨ S.h=1 ∨ S.h=2) ∧ 2*5+count S.b+count S.c > 5+8+S.off.card ∧
  noCollision S.i S.j S.b=true ∧ noCollision S.i S.j S.c=true

private instance (S : Shape 5) : Decidable (localBound S) := by
  unfold localBound
  infer_instance

private def found (S : Shape 5) : Prop :=
  (∃ route∈directCatalog,cert S route) ∨ (∃ pay∈paidCatalog,pay.1=S)

private instance (S : Shape 5) : Decidable (found S) := by
  unfold found
  infer_instance

private def options (i j : Core 5) : List (Option (Core 5)) :=
  none::(((List.finRange (5+1)).map some).filter (noCollision i j))

private theorem selectable (i j : Core 5) (b : Option (Core 5))
    (passes : noCollision i j b=true) : b∈options i j := by
  cases b with
  | none => exact List.mem_cons_self
  | some x => exact List.mem_cons_of_mem _ (List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩,passes⟩)

private def checked (h n : Nat) (pair : Fin 3) : Bool :=
  (Odd35StockSets.enumerate n (available (q:=5) h)).all fun row =>
    let ends := ends (q:=5) h pair
    let opts := options ends.1 ends.2
    opts.all fun b => opts.all fun c =>
      let S : Shape 5 := ⟨h,row.toFinset,ends.1,ends.2,b,c⟩
      decide (localBound S → found S)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem audit (h n : Nat) (allowed : h=0 ∨ h=1 ∨ h=2) (cap : n≤2) (pair : Fin 3) :
    checked h n pair=true := by
  have cases : n=0 ∨ n=1 ∨ n=2 := by omega
  have pairs : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  rcases allowed with rfl|rfl|rfl <;> rcases cases with rfl|rfl|rfl <;> rcases pairs with rfl|rfl|rfl <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem choose (h : Nat) (loss : Finset (Edge 5)) (pair : Fin 3)
    (b c : Option (Core 5))
    (legal : ∀ e∈loss,e∈available h) (small : loss.card≤2)
    (bound : localBound ⟨h,loss,(ends h pair).1,(ends h pair).2,b,c⟩) :
    let S : Shape 5 := ⟨h,loss,(ends h pair).1,(ends h pair).2,b,c⟩
    (∃ order,cert S order) ∨ (∃ P : Cover 5,P.valid S) := by
  obtain ⟨row,listed,eq⟩ := Odd35StockSets.covers loss.card _ loss rfl legal
  have done := List.all_eq_true.mp (audit h loss.card bound.1 small pair) row listed
  have gave := List.all_eq_true.mp (List.all_eq_true.mp done b (selectable _ _ b bound.2.2.1))
    c (selectable _ _ c bound.2.2.2)
  have result := of_decide_eq_true gave (by rwa [eq])
  rcases result with ⟨order,_,good⟩|⟨paid,inCat,same⟩
  · exact .inl ⟨order,eq ▸ good⟩
  have verified : (paidCatalog.all fun item=>decide (item.2.valid item.1))=true := by decide +kernel
  exact .inr ⟨paid.2,eq ▸ same ▸ of_decide_eq_true (List.all_eq_true.mp verified paid inCat)⟩

#print axioms choose
end Erdos556External.Odd35FiveLowCertificate
