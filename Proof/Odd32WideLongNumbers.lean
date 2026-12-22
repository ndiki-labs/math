module
import all OddLongDetoursCharged
import all EvenCyclicDepartureCapacity
import all Erdos556External.OddAdaptivePathAdvance

namespace Erdos556External.Odd32WideLongNumbers
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension OddLongDetoursCharged
set_option autoImplicit false
set_option maxRecDepth 32766
set_option maxHeartbeats 4000000

def width (p : Nat) : Nat := ([8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13][p-17]?).getD 8

theorem spacing {p : Nat} (lo : 17≤p) (hi : p≤62) :
    8≤width p ∧ EvenCyclicDepartureCapacity.blockCapacity p (width p) < min 25 (p+1) := by
  have checked : ∀ i : Fin 63,17≤ i.val →
      8≤width i.val ∧ EvenCyclicDepartureCapacity.blockCapacity i.val (width i.val)<min 25 (i.val+1) := by
    decide +kernel
  exact checked ⟨p,by omega⟩ lo

def Budget (p q a δ : Nat) : Prop :=
  3*(a-1)+3*q+(p+q+1)/((q+1)/4)<11+p+2+6 ∧
    a*((p+5)/2)/2+a*((q+2)/2)<11+(a-4)*δ+p+q+2+parityCredit p a+evenSavings q a

private instance (p q a δ : Nat) : Decidable (Budget p q a δ) := by
  unfold Budget
  infer_instance

private def enough (p q : Nat) : Bool :=
  decide (Budget p q 4 40) || (decide (Budget p q 5 40) || decide (Budget p q 6 40))

private def verify : Bool :=
  (List.range 46).all fun i =>
    let p := 17+i
    (List.range (width p-8)).all fun j => ((p==56 || p==57) && j==3) || enough p (7+j)

private theorem verified : verify=true := by decide +kernel

theorem sectors {p q δ : Nat} (floor : 17≤p) (cap : p≤62)
    (lo : 7≤q) (hi : q+2≤width p) (stock : 40≤δ) (ordinary : (p≠56 ∧ p≠57) ∨ q≠10) :
    ∃ a,4≤a ∧ a≤6 ∧ Budget p q a δ := by
  have row := List.all_eq_true.mp verified (p-17) (List.mem_range.mpr (by omega))
  simp only [show 17+(p-17)=p by omega] at row
  have column := List.all_eq_true.mp row (q-7) (List.mem_range.mpr (by omega))
  simp only [show 7+(q-7)=q by omega] at column
  have chosen : ∃ a,4≤a ∧ a≤6 ∧ Budget p q a 40 := by
    have test : enough p q = true := by
      rcases Bool.or_eq_true_iff.mp column with special | hit
      · simp only [Bool.and_eq_true, beq_iff_eq] at special
        rcases ordinary with out | out
        · simp only [Bool.or_eq_true_iff, beq_iff_eq] at special
          exact False.elim (special.1.elim out.1 out.2)
        · exact False.elim (out (by omega))
      exact hit
    rcases Bool.or_eq_true_iff.mp test with a | other
    · exact ⟨4,by decide,by decide,of_decide_eq_true a⟩
    rcases Bool.or_eq_true_iff.mp other with a | a
    · exact ⟨5,by decide,by decide,of_decide_eq_true a⟩
    exact ⟨6,by decide,by decide,of_decide_eq_true a⟩
  obtain ⟨a,lower,upper,first,second⟩ := chosen
  refine ⟨a,lower,upper,first,?_⟩
  have gain := Nat.mul_le_mul_left (a-4) stock
  omega

#print axioms sectors
end Erdos556External.Odd32WideLongNumbers
