module
import all C37DeparturePlan
import all Odd18LateRows

namespace Erdos556External.C37OrdinaryPathNumbers
open Odd18Ramp Odd18LateRows
set_option autoImplicit false

def Ready (s : Nat) : Prop :=
  ∀ p,16≤p → p≤34 → Nonempty (C37DeparturePlan.PathPlan s (minimumDegree 18 s) (links s) p)

def cell (table : Array (Nat×Nat)) (p : Nat) : Nat×Nat := table[p-16]?.getD (0,0)

def check (s : Nat) (table : Array (Nat×Nat)) : Bool :=
  (List.range 19).all fun i=>
    let p := 16+i
    C37DeparturePlan.pathRow s (minimumDegree 18 s) (links s) p (cell table p).1 (cell table p).2

theorem sound {s : Nat} {table : Array (Nat×Nat)} (valid : check s table=true) : Ready s := by
  intro p low high
  unfold check at valid
  have proof := List.all_eq_true.mp valid (p-16) (List.mem_range.mpr (by omega))
  change C37DeparturePlan.pathRow s (minimumDegree 18 s) (links s) (16+(p-16))
    (cell table (16+(p-16))).1 (cell table (16+(p-16))).2=true at proof
  rw [show 16+(p-16)=p by omega] at proof
  exact ⟨C37DeparturePlan.path_row_sound proof⟩

#print axioms sound
end Erdos556External.C37OrdinaryPathNumbers
