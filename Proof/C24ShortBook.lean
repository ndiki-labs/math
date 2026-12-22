module
import all C24ProfileTables

namespace Erdos556External.C24ShortBook
open C24ProfileTables
set_option autoImplicit false

def allowed (s p mode fan : Nat) : Prop :=
  let δ := degree s-1
  let k := links s-1
  let m := 4*degree s-s-3
  let count := s-1-(p+1)
  let payment := (fan+1)*(δ-(p+2)/2)
  match mode with
  | 0 => p+5≤m ∧ p+2≤δ
  | 1 => p≤12 ∧ 22≤δ ∧ p+1<k
  | 2 => 1≤fan ∧ p+fan+2≤δ ∧ (p+2)/2<k ∧
      count<6*(δ-(p+2)/2+1) ∧ count<(fan+3)*(δ-(p+2)/2+1) ∧
      p+3-m<2*(δ-(p+2)/2)
  | 3 => (p=14 ∨ p=15) ∧ p+3≤δ ∧ (p+2)/2<k ∧
      count<4*(δ-(p+2)/2+1)+(if p=14 then 10 else 9) ∧
      p+3-m<2*(δ-(p+2)/2)
  | 4 => p=15 ∧ δ=17 ∧ 8<k ∧ count<49
  | _ => False

instance (s p mode fan : Nat) : Decidable (allowed s p mode fan) := by
  unfold allowed
  split <;> infer_instance

def Ready (s : Nat) : Prop :=
  ∀ p,3≤p → p≤15 → ∃ mode fan,allowed s p mode fan

def cell (table : Array (Nat×Nat)) (p : Nat) : Nat×Nat := table[p-3]?.getD (6,0)

def check (s : Nat) (table : Array (Nat×Nat)) : Bool :=
  (List.range 13).all fun i=> let p := i+3
    decide (allowed s p (cell table p).1 (cell table p).2)

theorem sound {s : Nat} {table : Array (Nat×Nat)} (valid : check s table=true) : Ready s := by
  intro p low high
  have proof := List.all_eq_true.mp valid (p-3) (List.mem_range.mpr (by omega))
  change decide (allowed s (p-3+3) (cell table (p-3+3)).1 (cell table (p-3+3)).2)=true at proof
  rw [show p-3+3=p by omega] at proof
  exact ⟨_,_,of_decide_eq_true proof⟩
end Erdos556External.C24ShortBook
