module
import all C50CyclicDetourNumbers

namespace Erdos556External.C48CyclicOrderNumbers
open EvenAdaptiveDetourNumbers (pathStart)
open C50CyclicDetourNumbers
set_option autoImplicit false

structure OrderPlan (s d links : Nat) where
  degree : 30≤d
  density : s+15≤4*d
  stock : s+17≤4*d ∨ 40≤d
  linkFloor : 8≤links
  start : 8≤pathStart s d
  paths : ∀ p, pathStart s d≤p → p≤45 → PathPlan s d links p

def orderRow (s d links : Nat) (threshold width : Nat → Nat) : Bool :=
  decide (30≤d ∧ s+15≤4*d ∧ (s+17≤4*d ∨ 40≤d) ∧ 8≤links ∧ 8≤pathStart s d) &&
    (List.range (46-pathStart s d)).all fun i =>
      let p := pathStart s d+i
      pathRow s d links p (threshold p) (width p)

def order_row_sound {s d links : Nat} {threshold width : Nat → Nat}
    (checked : orderRow s d links threshold width=true) : OrderPlan s d links := by
  unfold orderRow at checked
  obtain ⟨row, paths⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨degree, density, stock, linkFloor, start⟩ := of_decide_eq_true row
  refine ⟨degree,density,stock,linkFloor,start,?_⟩
  intro p lower upper
  have test := List.all_eq_true.mp paths (p-pathStart s d) (List.mem_range.mpr (by omega))
  dsimp only at test
  rw [show pathStart s d+(p-pathStart s d)=p by omega] at test
  exact path_row_sound test

#print axioms order_row_sound
end Erdos556External.C48CyclicOrderNumbers
