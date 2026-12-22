module
import all C13CliqueTenRowLedger

/-! Christian Hissibini, private. Peel the physical bipartite cut
with separate degree charges on its marked and active shores. -/
namespace Erdos556External.C13CliqueSevenCorePeel

open RamseyC12 C13CliqueTenRowLedger
open C13PartitionEdgeLedger (directed symmetric)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

theorem erase_row {n : Nat} (G : Graph n) (A B : Finset (Fin n)) {z : Fin n} (hz : z∈A) :
    directed G A B=directed G (A.erase z) B+(row G B z).card := by
  classical
  rw [directed_rows,directed_rows]
  exact (Finset.sum_erase_add _ _ hz).symm

structure Remaining {n : Nat} (G : Graph n) (H A : Finset (Fin n)) (z w : Nat) where
  left : Finset (Fin n)
  right : Finset (Fin n)
  left_sub : left⊆H
  right_sub : right⊆A
  liveLeft : ∀ x∈left,z+1≤(row G right x).card
  liveRight : ∀ x∈right,w+1≤(row G left x).card
  bill : directed G H A+z*left.card+w*right.card≤directed G left right+z*H.card+w*A.card

theorem peel {n : Nat} (G : Graph n) (z w : Nat) (H A : Finset (Fin n)) :
    Nonempty (Remaining G H A z w) := by
  classical
  let P (k : Nat) := ∀ X Y : Finset (Fin n),X.card+Y.card=k → Nonempty (Remaining G X Y z w)
  have step (k : Nat) (ih : ∀ j < k,P j) : P k := by
    intro H A count
    by_cases lowLeft : ∃ x∈H,(row G A x).card≤z
    · obtain ⟨x,hx,light⟩ := lowLeft
      let D := H.erase x
      have size : D.card+1=H.card := Finset.card_erase_add_one hx
      obtain ⟨q⟩ := ih _ (by omega) D A rfl
      refine ⟨⟨q.left,q.right,q.left_sub.trans (Finset.erase_subset _ _),q.right_sub,
        q.liveLeft,q.liveRight,?_⟩⟩
      have edge := erase_row G H A hx
      have weights : z*H.card=z*D.card+z := by rw [←size,Nat.mul_add,Nat.mul_one]
      have prior := q.bill
      change directed G D A+z*q.left.card+w*q.right.card≤directed G q.left q.right+z*D.card+w*A.card at prior
      change directed G H A=directed G D A+(row G A x).card at edge
      omega
    by_cases lowRight : ∃ x∈A,(row G H x).card≤w
    · obtain ⟨x,hx,light⟩ := lowRight
      let D := A.erase x
      have size : D.card+1=A.card := Finset.card_erase_add_one hx
      obtain ⟨q⟩ := ih _ (by omega) H D rfl
      refine ⟨⟨q.left,q.right,q.left_sub,q.right_sub.trans (Finset.erase_subset _ _),
        q.liveLeft,q.liveRight,?_⟩⟩
      have edge := erase_row G A H hx
      rw [symmetric G A H,symmetric G (A.erase x) H] at edge
      have weights : w*A.card=w*D.card+w := by rw [←size,Nat.mul_add,Nat.mul_one]
      have prior := q.bill
      change directed G H D+z*q.left.card+w*q.right.card≤directed G q.left q.right+z*H.card+w*D.card at prior
      change directed G H A=directed G H D+(row G H x).card at edge
      omega
    exact ⟨⟨H,A,(fun _ h=>h),(fun _ h=>h),
      (fun x hx=>by have : ¬(row G A x).card≤z := fun h=>lowLeft ⟨x,hx,h⟩;omega),
      (fun x hx=>by have : ¬(row G H x).card≤w := fun h=>lowRight ⟨x,hx,h⟩;omega),
      le_rfl⟩⟩
  exact (Nat.strongRecOn (motive:=P) (H.card+A.card) step) H A rfl

#print axioms peel
end Erdos556External.C13CliqueSevenCorePeel
