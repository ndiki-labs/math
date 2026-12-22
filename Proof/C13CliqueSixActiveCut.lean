module
import all C13CliqueSixCut

/-! Christian Hissibini, private. Peel the actual cut, preserving the
four-edge saving when there is no 3-core and at least three vertices. -/
namespace Erdos556External.C13CliqueSixActiveCut

open RamseyC12 C13CliqueTenRowLedger C13CliqueSevenCorePeel
open C13PartitionEdgeLedger (directed symmetric)
open scoped BigOperators
set_option autoImplicit false

def emptyCap (x : Nat) : Nat := if x≤2 then x else 2*x-4

theorem peel {n : Nat} (G : Graph n) (H L : Finset (Fin n)) :
    directed G H L≤emptyCap (H.card+L.card) ∨
      ∃ C : Remaining G H L 2 2,C.left.Nonempty := by
  classical
  let claim (k : Nat) := ∀ X Y : Finset (Fin n),X.card+Y.card=k →
    directed G X Y≤emptyCap (X.card+Y.card) ∨ ∃ C : Remaining G X Y 2 2,C.left.Nonempty
  have step (k : Nat) (ih : ∀ j<k,claim j) : claim k := by
    intro X Y eq
    by_cases small : k≤3
    · left
      have term : directed G X Y≤X.card*Y.card := by
        rw [directed_rows]
        exact (Finset.sum_le_sum (s:=X) (fun x (_ : x∈X)=>
          Finset.card_le_card (Finset.filter_subset (fun y=>G.adj x y=true) Y))).trans_eq (by simp)
      have grid : ∀ a b : Fin 4,a.val+b.val≤3 → a.val*b.val≤emptyCap (a.val+b.val) := by decide +kernel
      exact term.trans (grid ⟨X.card,by omega⟩ ⟨Y.card,by omega⟩ (show X.card+Y.card≤3 by omega))
    by_cases left : ∃ x∈X,(row G Y x).card≤2
    · obtain ⟨v,hv,degree⟩ := left
      let X' := X.erase v
      have size : X'.card+1=X.card := Finset.card_erase_add_one hv
      have erased := erase_row G X Y hv
      change directed G X Y=directed G X' Y+(row G Y v).card at erased
      rcases ih (X'.card+Y.card) (by omega) X' Y rfl with light|⟨D,some⟩
      · left
        unfold emptyCap at light ⊢
        rw [if_neg (by omega : ¬X'.card+Y.card≤2)] at light
        rw [if_neg (by omega : ¬X.card+Y.card≤2)]
        omega
      right
      refine ⟨⟨D.left,D.right,D.left_sub.trans (Finset.erase_subset _ _),D.right_sub,
        D.liveLeft,D.liveRight,?_⟩,some⟩
      have bill := D.bill
      omega
    by_cases right : ∃ y∈Y,(row G X y).card≤2
    · obtain ⟨v,hv,degree⟩ := right
      let Y' := Y.erase v
      have size : Y'.card+1=Y.card := Finset.card_erase_add_one hv
      have erased := erase_row G Y X hv
      rw [symmetric G Y X,symmetric G (Y.erase v) X] at erased
      change directed G X Y=directed G X Y'+(row G X v).card at erased
      rcases ih (X.card+Y'.card) (by omega) X Y' rfl with light|⟨D,some⟩
      · left
        unfold emptyCap at light ⊢
        rw [if_neg (by omega : ¬X.card+Y'.card≤2)] at light
        rw [if_neg (by omega : ¬X.card+Y.card≤2)]
        omega
      right
      refine ⟨⟨D.left,D.right,D.left_sub,D.right_sub.trans (Finset.erase_subset _ _),
        D.liveLeft,D.liveRight,?_⟩,some⟩
      have bill := D.bill
      omega
    have nonempty : X.Nonempty := by
      by_contra! none
      have any : Y.Nonempty := by
        by_contra! other
        simp [none,other] at eq
        omega
      obtain ⟨v,hv⟩ := any
      exact right ⟨v,hv,by simp [none,row]⟩
    push Not at left right
    exact Or.inr ⟨⟨X,Y,Finset.Subset.refl _,Finset.Subset.refl _,left,right,le_rfl⟩,nonempty⟩
  exact (Nat.strongRecOn (motive:=claim) (H.card+L.card) step) H L rfl

#print axioms peel
end Erdos556External.C13CliqueSixActiveCut
