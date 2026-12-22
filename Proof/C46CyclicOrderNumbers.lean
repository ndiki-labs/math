module
import all EvenCyclicDepartureCapacity
import all Erdos556External.EvenAdaptiveDetourNumbers
import all OddLongDetoursCropped

/-! Private Erdős #556 collaboration under Christian Hissibini.
The C50 order plan combines the cyclic departure capacity with the charged long-window inequalities. -/
namespace Erdos556External.C46CyclicOrderNumbers

open EvenAdaptiveDetourNumbers (pathStart)
open OddLongDetoursCropped (parityCredit evenSavings)
set_option autoImplicit false

def LongMargin (s d p q a : Nat) : Prop :=
  3*(a-1)+3*q+(p+4*((q+1)/4))/((q+1)/4)+(s-1)<4*(d-1)+p+2+6 ∧
    a*((p+5)/2)/2+a*((q+2)/2)+(s-1)<
      a*(d-1)+p+q+2+parityCredit p a+evenSavings q a

instance (s d p q a : Nat) : Decidable (LongMargin s d p q a) := by
  unfold LongMargin
  infer_instance

def detour (s d p q : Nat) : Bool :=
  decide (LongMargin s d p q 4) ||
    (decide (LongMargin s d p q 5) || decide (LongMargin s d p q 6))

theorem detour_sound {s d p q : Nat} (checked : detour s d p q=true) :
    ∃ a,4≤a ∧ a≤6 ∧ LongMargin s d p q a := by
  unfold detour at checked
  rcases Bool.or_eq_true_iff.mp checked with first|tail
  · exact ⟨4,by decide,by decide,of_decide_eq_true first⟩
  rcases Bool.or_eq_true_iff.mp tail with middle|last
  · exact ⟨5,by decide,by decide,of_decide_eq_true middle⟩
  exact ⟨6,by decide,by decide,of_decide_eq_true last⟩

structure PathPlan (s d links p : Nat) where
  threshold : Nat
  width : Nat
  large : 7≤threshold
  connected : threshold≤links
  fits : threshold≤p+2
  wide : 8≤width
  margin : p+6≤4*((d-1)-(max 7 (threshold-1)-1))
  departs : EvenCyclicDepartureCapacity.Enough p width (threshold-1)
  detours : ∀ q, 7≤q → q+2≤width → ∃ a, 4≤a ∧ a≤6 ∧ LongMargin s d p q a

def pathRow (s d links p threshold width : Nat) : Bool :=
  decide (7≤threshold ∧ threshold≤links ∧ threshold≤p+2 ∧ 8≤width ∧
    p+6≤4*((d-1)-(max 7 (threshold-1)-1)) ∧ EvenCyclicDepartureCapacity.Enough p width (threshold-1)) &&
    (List.range (width-8)).all (fun j => detour s d p (7+j))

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
  exact detour_sound test

structure OrderPlan (s d links : Nat) where
  degree : 30≤d
  density : s+15≤4*d
  stock : s+17≤4*d ∨ 40≤d ∨ s+16≤4*d ∧ 39≤d
  linkFloor : 8≤links
  start : 8≤pathStart s d
  paths : ∀ p, pathStart s d≤p → p≤43 → PathPlan s d links p

def orderRow (s d links : Nat) (threshold width : Nat → Nat) : Bool :=
  decide (30≤d ∧ s+15≤4*d ∧ (s+17≤4*d ∨ 40≤d ∨ s+16≤4*d ∧ 39≤d) ∧ 8≤links ∧ 8≤pathStart s d) &&
    (List.range (44-pathStart s d)).all fun i =>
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
end Erdos556External.C46CyclicOrderNumbers
