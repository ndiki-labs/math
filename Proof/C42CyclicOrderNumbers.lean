module
import all C46CyclicOrderNumbers

namespace Erdos556External.C42CyclicOrderNumbers

open EvenAdaptiveDetourNumbers (pathStart)
open C46CyclicOrderNumbers (pathRow detour_sound)
set_option autoImplicit false

abbrev PathPlan := C46CyclicOrderNumbers.PathPlan
abbrev LongMargin := C46CyclicOrderNumbers.LongMargin

def Stock (s d : Nat) : Prop :=
  s+17≤4*d ∨ (s+15≤4*d ∧ 33≤d) ∨ (s+14≤4*d ∧ 35≤d) ∨
    (s+13≤4*d ∧ 36≤d) ∨ 37≤d

instance (s d : Nat) : Decidable (Stock s d) := by
  unfold Stock
  infer_instance

structure OrderPlan (s d links : Nat) where
  degree : 30≤d
  density : s+10≤4*d
  stock : Stock s d
  linkFloor : 8≤links
  start : 3≤pathStart s d
  paths : ∀ p, max 10 (pathStart s d)≤p → p≤39 → PathPlan s d links p
  narrow : ∀ p (low : max 10 (pathStart s d)≤p) (high : p≤39),
    4*d<s+13 → (paths p low high).width=8

def orderRow (s d links : Nat) (threshold width : Nat → Nat) : Bool :=
  let start := max 10 (pathStart s d)
  decide (30≤d ∧ s+10≤4*d ∧ Stock s d ∧ 8≤links ∧ 3≤pathStart s d) &&
    (List.range (40-start)).all (fun i =>
      let p := start+i
      pathRow s d links p (threshold p) (width p) && decide (s+13≤4*d ∨ width p=8))

def order_row_sound {s d links : Nat} {threshold width : Nat → Nat}
    (checked : orderRow s d links threshold width=true) : OrderPlan s d links := by
  let start := max 10 (pathStart s d)
  unfold orderRow at checked
  obtain ⟨row,paths⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨degree,density,stock,linksBound,startLow⟩ := of_decide_eq_true row
  have checked_at (p : Nat) (lower : start≤p) (upper : p≤39) :
      pathRow s d links p (threshold p) (width p)=true ∧ (s+13≤4*d ∨ width p=8) := by
    have cut : p-start < 40-start := by omega
    have test := List.all_eq_true.mp paths (p-start) (List.mem_range.mpr cut)
    have index : start+(p-start)=p := by omega
    change (pathRow s d links (start+(p-start)) (threshold (start+(p-start))) (width (start+(p-start))) &&
      decide (s+13≤4*d ∨ width (start+(p-start))=8))=true at test
    rw [index] at test
    have combined := Bool.and_eq_true_iff.mp test
    exact ⟨combined.1,of_decide_eq_true combined.2⟩
  let plan (p : Nat) (lower : start≤p) (upper : p≤39) : PathPlan s d links p := by
    have tests := (checked_at p lower upper).1
    unfold pathRow at tests
    have pair := Bool.and_eq_true_iff.mp tests
    have numeric := of_decide_eq_true pair.1
    refine ⟨threshold p,width p,numeric.1,numeric.2.1,numeric.2.2.1,numeric.2.2.2.1,
      numeric.2.2.2.2.1,numeric.2.2.2.2.2,?_⟩
    intro q long budget
    have chosen := List.all_eq_true.mp pair.2 (q-7) (List.mem_range.mpr (by omega))
    rw [show 7+(q-7)=q by omega] at chosen
    exact detour_sound chosen
  refine ⟨degree,density,stock,linksBound,startLow,plan,?_⟩
  intro p lower upper small
  have width_eq : (plan p lower upper).width=width p := rfl
  rw [width_eq]
  exact (checked_at p lower upper).2.resolve_left (Nat.not_le.mpr small)

#print axioms order_row_sound
end Erdos556External.C42CyclicOrderNumbers
