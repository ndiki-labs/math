module
import all EvenCyclicDepartureCapacity
import all Erdos556External.EvenAdaptiveDetourNumbers
import all OddLongDetoursCharged

/-! Private Erdős #556 collaboration under Christian Hissibini.
The C50 order plan combines the cyclic departure capacity with the charged long-window inequalities. -/
namespace Erdos556External.C50CyclicDetourNumbers

open EvenAdaptiveDetourNumbers (pathStart)
open OddLongDetoursCharged (parityCredit evenSavings)
set_option autoImplicit false

def LongMargin (s d p q a : Nat) : Prop :=
  3*(a-1)+3*q+(p+q+1)/((q+1)/4)+(s-1)<4*(d-1)+p+2+6 ∧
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

structure OrderPlan (k s d links : Nat) where
  degree : k+6≤d
  density : s+16≤4*d
  stock : s+17≤4*d ∨ 41≤d
  linkFloor : 8≤links
  start : 9≤pathStart s d
  paths : ∀ p, pathStart s d≤p → p≤2*k-3 → PathPlan s d links p

def orderRow (k s d links : Nat) (threshold width : Nat → Nat) : Bool :=
  decide (k+6≤d ∧ s+16≤4*d ∧ (s+17≤4*d ∨ 41≤d) ∧ 8≤links ∧ 9≤pathStart s d) &&
    (List.range (2*k-2-pathStart s d)).all fun i =>
      let p := pathStart s d+i
      pathRow s d links p (threshold p) (width p)

def order_row_sound {k s d links : Nat} {threshold width : Nat → Nat}
    (checked : orderRow k s d links threshold width=true) : OrderPlan k s d links := by
  unfold orderRow at checked
  obtain ⟨row, paths⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨degree, density, stock, linkFloor, start⟩ := of_decide_eq_true row
  refine ⟨degree,density,stock,linkFloor,start,?_⟩
  intro p lower upper
  have test := List.all_eq_true.mp paths (p-pathStart s d) (List.mem_range.mpr (by omega))
  dsimp only at test
  rw [show pathStart s d+(p-pathStart s d)=p by omega] at test
  exact path_row_sound test

#print axioms detour_sound
#print axioms path_row_sound
#print axioms order_row_sound

end Erdos556External.C50CyclicDetourNumbers
