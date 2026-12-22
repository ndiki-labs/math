module
import all C46CyclicOrderNumbers
import all C38ExteriorBlock5

namespace Erdos556External.C38CyclicOrderNumbers

open EvenAdaptiveDetourNumbers (pathStart)
set_option autoImplicit false

abbrev LongMargin := C46CyclicOrderNumbers.LongMargin

structure PathPlan (s d links p : Nat) where
  threshold : Nat
  width : Nat
  large : 7≤threshold
  connected : threshold≤links
  fits : threshold≤p+2
  wide : 8≤width
  margin : p+5≤4*((d-1)-(max 7 (threshold-1)-1))
  departs : EvenCyclicDepartureCapacity.Enough p width (threshold-1)
  detours : ∀ q, 7≤q → q+2≤width → ∃ a, 4≤a ∧ a≤6 ∧ LongMargin s d p q a

def pathRow (s d links p threshold width : Nat) : Bool :=
  decide (7≤threshold ∧ threshold≤links ∧ threshold≤p+2 ∧ 8≤width ∧
    p+5≤4*((d-1)-(max 7 (threshold-1)-1)) ∧ EvenCyclicDepartureCapacity.Enough p width (threshold-1)) &&
    (List.range (width-8)).all (fun j => C46CyclicOrderNumbers.detour s d p (7+j))

def path_row_sound {s d links p threshold width : Nat}
    (checked : pathRow s d links p threshold width=true) :
    PathPlan s d links p := by
  unfold pathRow at checked
  obtain ⟨row, detours⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨large, connected, fits, wide, margin, departs⟩ := of_decide_eq_true row
  refine ⟨threshold,width,large,connected,fits,wide,margin,departs,?_⟩
  intro q long budget
  have test := List.all_eq_true.mp detours (q-7) (List.mem_range.mpr (by omega))
  rw [show 7+(q-7)=q by omega] at test
  exact C46CyclicOrderNumbers.detour_sound test

def Stock (s d : Nat) : Prop :=
  s+17≤4*d ∨ (s+15≤4*d ∧ 28≤d) ∨ (s+14≤4*d ∧ 32≤d) ∨
    (s+13≤4*d ∧ 32≤d) ∨ (s+12≤4*d ∧ 31≤d) ∨ (s+11≤4*d ∧ 32≤d) ∨
    (s+10≤4*d ∧ 34≤d) ∨ 37≤d

instance (s d : Nat) : Decidable (Stock s d) := by
  unfold Stock
  infer_instance

structure OrderPlan (s d links : Nat) where
  degree : 27≤d
  density : s+9≤4*d
  stock : Stock s d
  linkFloor : 8≤links
  start : 2≤pathStart s d
  paths : ∀ p, max 10 (pathStart s d)≤p → p≤35 → PathPlan s d links p
  narrow : ∀ p (low : max 10 (pathStart s d)≤p) (high : p≤35),
    4*d<s+13 → (paths p low high).width=8

def orderRow (s d links : Nat) (threshold width : Nat → Nat) : Bool :=
  let start := max 10 (pathStart s d)
  decide (27≤d ∧ s+9≤4*d ∧ Stock s d ∧ 8≤links ∧ 2≤pathStart s d) &&
    (List.range (36-start)).all (fun i =>
      let p := start+i
      pathRow s d links p (threshold p) (width p) && decide (s+13≤4*d ∨ width p=8))

def order_row_sound {s d links : Nat} {threshold width : Nat → Nat}
    (checked : orderRow s d links threshold width=true) : OrderPlan s d links := by
  let start := max 10 (pathStart s d)
  unfold orderRow at checked
  obtain ⟨row,paths⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨degree,density,stock,linksBound,startLow⟩ := of_decide_eq_true row
  have checked_at (p : Nat) (lower : start≤p) (upper : p≤35) :
      pathRow s d links p (threshold p) (width p)=true ∧ (s+13≤4*d ∨ width p=8) := by
    have cut : p-start < 36-start := by omega
    have test := List.all_eq_true.mp paths (p-start) (List.mem_range.mpr cut)
    have index : start+(p-start)=p := by omega
    change (pathRow s d links (start+(p-start)) (threshold (start+(p-start))) (width (start+(p-start))) &&
      decide (s+13≤4*d ∨ width (start+(p-start))=8))=true at test
    rw [index] at test
    have combined := Bool.and_eq_true_iff.mp test
    exact ⟨combined.1,of_decide_eq_true combined.2⟩
  let plan (p : Nat) (lower : start≤p) (upper : p≤35) : PathPlan s d links p := by
    have tests := (checked_at p lower upper).1
    unfold pathRow at tests
    have pair := Bool.and_eq_true_iff.mp tests
    have numeric := of_decide_eq_true pair.1
    refine ⟨threshold p,width p,numeric.1,numeric.2.1,numeric.2.2.1,numeric.2.2.2.1,
      numeric.2.2.2.2.1,numeric.2.2.2.2.2,?_⟩
    intro q long budget
    have chosen := List.all_eq_true.mp pair.2 (q-7) (List.mem_range.mpr (by omega))
    rw [show 7+(q-7)=q by omega] at chosen
    exact C46CyclicOrderNumbers.detour_sound chosen
  refine ⟨degree,density,stock,linksBound,startLow,plan,?_⟩
  intro p lower upper small
  have width_eq : (plan p lower upper).width=width p := rfl
  rw [width_eq]
  exact (checked_at p lower upper).2.resolve_left (Nat.not_le.mpr small)

#print axioms order_row_sound
end Erdos556External.C38CyclicOrderNumbers
