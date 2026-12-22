module
import all Erdos556External.Even47DetourIncidence
namespace Erdos556External.Odd37FiveFanOrders

open Erdos556.OddWindows
set_option autoImplicit false
set_option maxRecDepth 16384

def allowed (h : Nat) (i j k : Fin 6) (a b : Fin 7) : Prop :=
  if a.val=6 then b.val=i.val ∨ b.val=j.val ∨ b.val=k.val
  else if b.val=6 then a.val=i.val ∨ a.val=j.val ∨ a.val=k.val
  else a ≠ b ∧ (a.val+1=b.val ∨ b.val+1=a.val ∨
      a.val=h+1 ∨ a.val=h+2 ∨ b.val=h+1 ∨ b.val=h+2)

instance (h : Nat) (i j k : Fin 6) (a b : Fin 7) : Decidable (allowed h i j k a b) := by
  unfold allowed
  infer_instance

private def certificate : Nat → Nat → Nat → Nat → List (Fin 7)
  | 0, 0, 2, 1 => [0, 1, 6, 2, 3, 4, 5]
  | 0, 0, 2, 3 => [0, 1, 2, 6, 3, 4, 5]
  | 0, 0, 2, 4 => [0, 1, 3, 2, 6, 4, 5]
  | 0, 0, 2, 5 => [0, 1, 3, 4, 2, 6, 5]
  | 0, 0, 3, 1 => [0, 1, 6, 3, 2, 4, 5]
  | 0, 0, 3, 2 => [0, 1, 2, 6, 3, 4, 5]
  | 0, 0, 3, 4 => [0, 1, 2, 3, 6, 4, 5]
  | 0, 0, 3, 5 => [0, 1, 2, 4, 3, 6, 5]
  | 0, 1, 3, 0 => [0, 1, 6, 3, 2, 4, 5]
  | 0, 1, 3, 2 => [0, 1, 2, 6, 3, 4, 5]
  | 0, 1, 3, 4 => [0, 1, 2, 3, 6, 4, 5]
  | 0, 1, 3, 5 => [0, 1, 2, 4, 3, 6, 5]
  | 1, 1, 3, 0 => [0, 1, 6, 3, 2, 4, 5]
  | 1, 1, 3, 2 => [0, 1, 2, 6, 3, 4, 5]
  | 1, 1, 3, 4 => [0, 1, 2, 3, 6, 4, 5]
  | 1, 1, 3, 5 => [0, 1, 2, 4, 3, 6, 5]
  | 1, 1, 4, 0 => [0, 1, 6, 4, 2, 3, 5]
  | 1, 1, 4, 2 => [0, 1, 2, 6, 4, 3, 5]
  | 1, 1, 4, 3 => [0, 1, 2, 3, 6, 4, 5]
  | 1, 1, 4, 5 => [0, 1, 2, 3, 4, 6, 5]
  | 1, 2, 4, 0 => [0, 1, 2, 6, 4, 3, 5]
  | 1, 2, 4, 1 => [0, 1, 2, 6, 4, 3, 5]
  | 1, 2, 4, 3 => [0, 1, 2, 3, 6, 4, 5]
  | 1, 2, 4, 5 => [0, 1, 2, 3, 4, 6, 5]
  | 2, 2, 4, 0 => [0, 1, 2, 6, 4, 3, 5]
  | 2, 2, 4, 1 => [0, 1, 2, 6, 4, 3, 5]
  | 2, 2, 4, 3 => [0, 1, 2, 3, 6, 4, 5]
  | 2, 2, 4, 5 => [0, 1, 2, 3, 4, 6, 5]
  | 2, 2, 5, 0 => [0, 1, 3, 4, 2, 6, 5]
  | 2, 2, 5, 1 => [0, 1, 3, 4, 2, 6, 5]
  | 2, 2, 5, 3 => [0, 1, 2, 4, 3, 6, 5]
  | 2, 2, 5, 4 => [0, 1, 2, 3, 4, 6, 5]
  | 2, 3, 5, 0 => [0, 1, 2, 4, 3, 6, 5]
  | 2, 3, 5, 1 => [0, 1, 2, 4, 3, 6, 5]
  | 2, 3, 5, 2 => [0, 1, 2, 4, 3, 6, 5]
  | 2, 3, 5, 4 => [0, 1, 2, 3, 4, 6, 5]
  | _, _, _, _ => []

private def order (h : Nat) (i j k : Fin 6) (v : Fin 7) : Fin 7 :=
  (certificate h i.val j.val k.val)[v.val]?.getD 0

def Ready (h : Nat) (i j k : Fin 6) : Prop :=
  Function.Injective (order h i j k) ∧ order h i j k 0=0 ∧ order h i j k 6=5 ∧
    ∀ v : Fin 6, allowed h i j k (order h i j k v.castSucc) (order h i j k v.succ)

instance (h : Nat) (i j k : Fin 6) : Decidable (Ready h i j k) := by
  unfold Ready Function.Injective
  infer_instance

private theorem checked (h : Fin 3) :
    ∀ i j k : Fin 6,h.val ≤ i.val → i.val+2 ≤ j.val → j.val ≤ h.val+3 → k ≠ i → k ≠ j →
      Ready h.val i j k := by
  fin_cases h <;> decide +kernel

theorem choose (h : Nat) (i j k : Fin 6) (room : h+3 ≤ 5)
    (low : h ≤ i.val) (separate : i.val+2 ≤ j.val) (high : j.val ≤ h+3) (notFirst : k ≠ i) (notLast : k ≠ j) :
    ∃ f : Fin 7→Fin 7,Function.Injective f ∧ f 0=0 ∧ f 6=5 ∧
      ∀ v : Fin 6,allowed h i j k (f v.castSucc) (f v.succ) := by
  exact ⟨order h i j k,checked ⟨h,by omega⟩ i j k low separate high notFirst notLast⟩

#print axioms choose
end Erdos556External.Odd37FiveFanOrders
