module
import all C24DeparturePlan

namespace Erdos556External.C24PathBook
open C24ProfileTables C24DeparturePlan EvenAdaptiveDetourNumbers
set_option autoImplicit false

def Ready (s : Nat) : Prop :=
  ∀ p,16≤p → p≤21 → pathStart s (degree s)≤p → Nonempty (Plan s (degree s) (links s) p)

def cell (table : Array (Nat×Nat×Nat)) (p : Nat) : Nat×Nat×Nat := table[p-16]?.getD (0,0,0)

def Valid (s : Nat) (table : Array (Nat×Nat×Nat)) : Prop :=
  ∀ p : Fin 22,16≤p.val → pathStart s (degree s)≤p.val →
    let row := cell table p.val
    check s (degree s) (links s) p.val row.1 row.2.1 row.2.2=true

instance (s : Nat) (table : Array (Nat×Nat×Nat)) : Decidable (Valid s table) := by
  unfold Valid
  infer_instance

theorem ready_of_check {s : Nat} {table : Array (Nat×Nat×Nat)} (valid : Valid s table) : Ready s := by
  intro p long roof start
  exact ⟨sound (valid ⟨p,by omega⟩ long start)⟩

end Erdos556External.C24PathBook
