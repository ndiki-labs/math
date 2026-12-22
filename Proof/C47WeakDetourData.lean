module
import all C32WeakDetourData

namespace Erdos556External.C47WeakDetourData
open C32WeakDetourData
open scoped BigOperators
set_option autoImplicit false

def charge (k : Nat) : Nat :=
  if k=5 then 42 else if k=6 then 72 else if k=7 then 102 else 0

theorem charge_le (k : Nat) {δ surplus : Nat} (stock : 30≤δ) (credit : 42≤δ+surplus)
    (heavier : 72≤2*δ+surplus) : charge k≤(k-4)*δ+surplus := by
  unfold charge
  split_ifs with five six seven
  · subst k
    omega
  · subst k
    omega
  · subst k
    omega
  omega

def rangeGuard {q : Nat} (p weight : Nat) (W : Plan q) : Prop :=
  W.carrier.length+W.detached.length*((p+2)/2)+weight <
    charge (W.carried.length+W.detached.length)+q+2+3+
      (p+W.carrier.length)/(W.carried.length+1)

instance {q : Nat} (p weight : Nat) (W : Plan q) : Decidable (rangeGuard p weight W) := by
  unfold rangeGuard
  infer_instance

def Extra {q : Nat} (S : State q) (W : Plan q) : Prop :=
  let weight := coreCharge S W+(∑ j : Fin 3,tagCharge S W j)
  ∀ p : Fin 45,16≤p.val → rangeGuard p.val weight W

instance {q : Nat} (S : State q) (W : Plan q) : Decidable (Extra S W) := by
  unfold Extra
  infer_instance

def Certificate {q : Nat} (B C : Finset (Core q)) : Prop :=
  ∃ a : Core q,a∉B ∧ a∉C ∧
    ((∃ route,Direct ⟨B,C,a⟩ route) ∨ (∃ W,Verified ⟨B,C,a⟩ W ∧ Extra ⟨B,C,a⟩ W))

def Checks {q : Nat} (B C : Finset (Core q)) : Option (Step q)→Prop
  | none => False
  | some (.direct _ _) => True
  | some (.pay a w) => Extra ⟨B,C,a⟩ w

instance {q : Nat} (B C : Finset (Core q)) (choice : Option (Step q)) :
    Decidable (Checks B C choice) := by
  cases choice with
  | none => exact instDecidableFalse
  | some c => cases c <;> unfold Checks <;> infer_instance

theorem certificate {q : Nat} (B C : Finset (Core q)) (choice : Option (Step q))
    (old : Accepts B C choice) (proof : Checks B C choice) : Certificate B C := by
  cases choice with
  | none => exact old.elim
  | some choice => cases choice with
    | direct a route => exact ⟨a,old.1,old.2.1,.inl ⟨route,old.2.2⟩⟩
    | pay a plan => exact ⟨a,old.1,old.2.1,.inr ⟨plan,old.2.2,proof⟩⟩

end Erdos556External.C47WeakDetourData
