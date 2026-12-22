module
import all C46CyclicOrderNumbers

namespace Erdos556External.C44CyclicOrderNumbers

open EvenAdaptiveDetourNumbers (pathStart)
open C46CyclicOrderNumbers (pathRow path_row_sound)
set_option autoImplicit false

abbrev PathPlan := C46CyclicOrderNumbers.PathPlan
abbrev LongMargin := C46CyclicOrderNumbers.LongMargin

structure OrderPlan (s d links : Nat) where
  degree : 30≤d
  density : s+13≤4*d
  stock : s+17≤4*d ∨ (s+14≤4*d ∧ 36≤d) ∨ 38≤d
  linkFloor : 8≤links
  start : 6≤pathStart s d
  paths : ∀ p, max 10 (pathStart s d)≤p → p≤41 → PathPlan s d links p

def orderRow (s d links : Nat) (threshold width : Nat → Nat) : Bool :=
  let start := max 10 (pathStart s d)
  decide (30≤d ∧ s+13≤4*d ∧ (s+17≤4*d ∨ (s+14≤4*d ∧ 36≤d) ∨ 38≤d) ∧
    8≤links ∧ 6≤pathStart s d) &&
    (List.range (42-start)).all (fun i => pathRow s d links (start+i) (threshold (start+i)) (width (start+i)))

def order_row_sound {s d links : Nat} {threshold width : Nat → Nat}
    (checked : orderRow s d links threshold width=true) : OrderPlan s d links := by
  let start := max 10 (pathStart s d)
  unfold orderRow at checked
  obtain ⟨row,paths⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨degree,density,stock,links,startLow⟩ := of_decide_eq_true row
  refine ⟨degree,density,stock,links,startLow,?_⟩
  intro p lower upper
  have cut : p-start < 42-start := by change start≤p at lower; omega
  have test := List.all_eq_true.mp paths (p-start) (List.mem_range.mpr cut)
  have index : start+(p-start)=p := by omega
  change pathRow s d _ (start+(p-start)) (threshold (start+(p-start))) (width (start+(p-start)))=true at test
  rw [index] at test
  exact path_row_sound test

#print axioms order_row_sound
end Erdos556External.C44CyclicOrderNumbers
