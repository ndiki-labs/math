module
import all Erdos556External.TailJReturnRecruitment
import Mathlib.Tactic.Ring

/-! Private #556, Christian Hissibini. Support for the full J-return lot.
r85 IMPAIRS-HALL-FERMETURE-UNIFORME.md: the universal m=1499+5h+i
majorant, with the exact initial integer inequality and the four factor
ratios <=101/100. Pure natural cross-multiplication avoids floating point.
This is ONLY the numerical strict inequality. Its finite-choice/event
fidelity and actual disjoint reserve recruitment remain separate and OPEN.
No arithmetic theorem below is separately admitted/counted as progress.
-/
namespace Erdos556External.TailReserveInequality
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024

def factors (h : Nat) := (877+3*h)*(876+3*h)*(463+2*h)*(462+2*h)

theorem factor_step (h : Nat) : 100^4*factors (h+1)≤101^4*factors h := by
  have a : 100*(877+3*(h+1))≤101*(877+3*h) := by omega
  have b : 100*(876+3*(h+1))≤101*(876+3*h) := by omega
  have c : 100*(463+2*(h+1))≤101*(463+2*h) := by omega
  have d : 100*(462+2*(h+1))≤101*(462+2*h) := by omega
  calc
    _ = (100*(877+3*(h+1)))*(100*(876+3*(h+1)))*
        (100*(463+2*(h+1)))*(100*(462+2*(h+1))) := by unfold factors;ring
    _ ≤ (101*(877+3*h))*(101*(876+3*h))*(101*(463+2*h))*(101*(462+2*h)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul a b) c) d
    _ = _ := by unfold factors;ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem initial_exact : factors 0*949^229*946^230<4*1000^459 := by decide

theorem universal_blocks (h : Nat) :
    factors h*949^229*946^(230+2*h)<4*1000^(459+2*h) := by
  induction h with
  | zero => simpa using initial_exact
  | succ h ih =>
    have step := factor_step h
    have ratio : 101^4*946^2≤100^4*1000^2 := by decide
    have nextExponent : 230+2*(h+1)=(230+2*h)+2 := by omega
    have nextTotal : 459+2*(h+1)=(459+2*h)+2 := by omega
    let A := factors (h+1)*949^229*946^(230+2*(h+1))
    let B := 4*1000^(459+2*(h+1))
    have scaled : 100^4*A<100^4*B := by
      calc
        100^4*A = (100^4*factors (h+1))*949^229*946^(230+2*h)*946^2 := by
          dsimp [A];rw [nextExponent,pow_add];ring
        _ ≤ (101^4*factors h)*949^229*946^(230+2*h)*946^2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ step))
        _ = (101^4*946^2)*(factors h*949^229*946^(230+2*h)) := by ring
        _ ≤ (100^4*1000^2)*(factors h*949^229*946^(230+2*h)) := Nat.mul_le_mul_right _ ratio
        _ < (100^4*1000^2)*(4*1000^(459+2*h)) :=
          Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ = 100^4*B := by dsimp [B];rw [nextTotal,pow_add];ring
    have result : A<B := by
      apply Nat.lt_of_not_ge
      intro opposite
      exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left (100^4) opposite)) scaled
    exact result

theorem base_monotone (k : Nat) : 946^k≤1000^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact Nat.mul_le_mul ih (by decide)

def marks (m : Nat) := 2*m/5-138

theorem source_parameters {m : Nat} (tail : 1499≤m) :
    ∃ h : Nat,
      Erdos556.ReserveWindow798.witnessOrder m≤877+3*h ∧
      461+2*h≤marks m ∧ marks m≤463+2*h := by
  refine ⟨(m-1499)/5,?_,?_,?_⟩ <;>
    simp only [Erdos556.ReserveWindow798.witnessOrder,marks] <;> omega

theorem strict_union_majorant {m : Nat} (tail : 1499≤m) :
    Erdos556.ReserveWindow798.witnessOrder m*(Erdos556.ReserveWindow798.witnessOrder m-1)*
      marks m*(marks m-1)*949^229*946^(marks m-231)<4*1000^(marks m-2) := by
  obtain ⟨h,gBound,cLower,cUpper⟩ := source_parameters tail
  let a := Erdos556.ReserveWindow798.witnessOrder m*(Erdos556.ReserveWindow798.witnessOrder m-1)*
    marks m*(marks m-1)
  have coefficients : a≤factors h := by
    unfold a factors
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul gBound (by omega)) cUpper) (by omega)
  let k := (marks m-231)-(230+2*h)
  have e : marks m-231=230+2*h+k := by dsimp only [k];omega
  have t : marks m-2=459+2*h+k := by dsimp only [k];omega
  change a*949^229*946^(marks m-231)<4*1000^(marks m-2)
  calc
    _ = (a*949^229*946^(230+2*h))*946^k := by rw [e,pow_add];ring
    _ ≤ (factors h*949^229*946^(230+2*h))*1000^k :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ coefficients)) (base_monotone k)
    _ < (4*1000^(459+2*h))*1000^k :=
      Nat.mul_lt_mul_of_pos_right (universal_blocks h) (Nat.pow_pos (by decide))
    _ = _ := by rw [t,pow_add];ring

#print axioms Erdos556External.TailReserveInequality.strict_union_majorant
end Erdos556External.TailReserveInequality
