module
import all OddLongDetoursCharged
import all Odd35OrdinaryRoutes23
import all Erdos556External.OddAdaptivePathAdvance

namespace Erdos556External.Odd33NarrowLongNumbers
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension OddLongDetoursCharged
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def Budget (p q a δ : Nat) : Prop :=
  3*(a-1)+3*q+(p+q+1)/((q+1)/4)<19+p+2+6 ∧
    a*((p+5)/2)/2+a*((q+2)/2)<19+(a-4)*δ+p+q+2+parityCredit p a+evenSavings q a

private instance (p q a δ : Nat) : Decidable (Budget p q a δ) := by
  unfold Budget
  infer_instance

private def enough (p q : Nat) : Bool :=
  decide (Budget p q 4 50) || (decide (Budget p q 5 50) || decide (Budget p q 6 50))

private def verify : Bool :=
  (List.range 48).all fun i =>
    let p := 17+i
    (List.range (Odd35OrdinaryRoutes23.width 35 p-8)).all fun j => enough p (7+j)

private theorem verified : verify=true := by decide +kernel

theorem sectors {p q δ : Nat} (floor : 17≤p) (cap : p≤64)
    (lo : 7≤q) (hi : q+2≤Odd35OrdinaryRoutes23.width 35 p) (stock : 50≤δ) :
    ∃ a,4≤a ∧ a≤6 ∧ Budget p q a δ := by
  have row := List.all_eq_true.mp verified (p-17) (List.mem_range.mpr (by omega))
  simp only [show 17+(p-17)=p by omega] at row
  have column := List.all_eq_true.mp row (q-7) (List.mem_range.mpr (by omega))
  simp only [show 7+(q-7)=q by omega] at column
  have chosen : ∃ a,4≤a ∧ a≤6 ∧ Budget p q a 50 := by
    rcases Bool.or_eq_true_iff.mp column with a | other
    · exact ⟨4,by decide,by decide,of_decide_eq_true a⟩
    rcases Bool.or_eq_true_iff.mp other with a | a
    · exact ⟨5,by decide,by decide,of_decide_eq_true a⟩
    exact ⟨6,by decide,by decide,of_decide_eq_true a⟩
  obtain ⟨a,lower,upper,first,second⟩ := chosen
  refine ⟨a,lower,upper,first,?_⟩
  have gain := Nat.mul_le_mul_left (a-4) stock
  omega

#print axioms sectors
end Erdos556External.Odd33NarrowLongNumbers
