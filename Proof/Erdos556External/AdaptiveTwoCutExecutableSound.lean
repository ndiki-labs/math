module
import all Erdos556External.AdaptiveTwoCutExecutable
import all Erdos556External.AdaptiveTwoCutChecker
import Mathlib.Tactic.Ring

/-! Christian Hissibini, private. The executable certificate is
extensionally equal to the genuine extremal caps and is consumed
only after the Lean slice-coverage theorem. -/
namespace Erdos556External.AdaptiveTwoCutExecutableSound

open VariableHereditaryCore AdaptiveTwoCutChecker
set_option autoImplicit false

private def quarter (d : Nat) : Nat := (2*(d/4)+d%4)*(d/4+1)

private theorem quarter_step (d : Nat) :
    quarter (d+1)=quarter d+d/4+1 := by
  let q := d/4
  let r := d%4
  have same : d=4*q+r := by dsimp only [q,r];omega
  have bound : r<4 := by dsimp only [r];omega
  by_cases roll : r=3
  · have div : (d+1)/4=q+1 := by omega
    have rem : (d+1)%4=0 := by omega
    simp only [quarter,div,rem,Nat.add_zero,show d/4=q by rfl,show d%4=3 from roll] <;> ring
  have div : (d+1)/4=q := by omega
  have rem : (d+1)%4=r+1 := by omega
  simp only [quarter,div,rem,show d/4=q by rfl,show d%4=r by rfl] <;> ring

theorem ramp_formula {m C : Nat} (room : 2*C+1≤m) (d : Nat) :
    ceiling m C (4*m+d)=4*m*m+(m+C)*d+quarter d := by
  induction d with
  | zero =>
    have base := base_value m C room
    simpa [quarter] using base
  | succ d ih =>
    have next := ceiling_step m C (4*m+d) (by omega)
    have arithmetic : (4*m+d+4)/4=m+d/4+1 := by omega
    rw [arithmetic,ih] at next
    rw [show 4*m+d.succ=(4*m+d)+1 by omega,next,quarter_step]
    ring

private theorem choose_matches (s : Nat) : AdaptiveTwoCutExecutable.chooseTwo s=Nat.choose s 2 := by
  have twice := InitialHereditaryCore.choose_twice s
  unfold AdaptiveTwoCutExecutable.chooseTwo
  omega

theorem cap_matches {m b s : Nat} (positive : 1≤b) (room : 2*(b-1)+1≤m) :
    AdaptiveTwoCutExecutable.cap m b s=AdaptiveCutCaps.cap m (b-1) s := by
  by_cases small : s≤2*m
  · simp only [AdaptiveTwoCutExecutable.cap,AdaptiveCutCaps.cap,if_pos small,choose_matches]
  by_cases middle : s≤4*m
  · simp only [AdaptiveTwoCutExecutable.cap,AdaptiveCutCaps.cap,if_neg small,if_pos middle,choose_matches]
  simp only [AdaptiveTwoCutExecutable.cap,AdaptiveCutCaps.cap,if_neg small,if_neg middle]
  have sum : 4*m+(s-4*m)=s := by omega
  have compare := ramp_formula room (s-4*m)
  rw [sum] at compare
  have adjust : m+b-1=m+(b-1) := by omega
  simpa only [adjust,quarter] using compare.symm

theorem interval_matches {m b s t lo hi : Nat} (positive : 1≤b) (room : 2*(b-1)+1≤m) :
    AdaptiveTwoCutExecutable.interval m b s t lo hi=intervalCheck m (b-1) s t lo hi := by
  unfold AdaptiveTwoCutExecutable.interval intervalCheck AdaptiveCutEndpointCoverage.endpoints
  congr 1
  funext a
  simp only [cap_matches positive room]
  by_cases lower : lo≤a
  · by_cases upper : a≤hi
    · simp [lower,upper]
    simp [lower,upper]
  simp [lower]

theorem row_matches {m s t : Nat} (large : 128≤m) :
    AdaptiveTwoCutExecutable.separation m s t=separatorCheck m (m/8) s t := by
  have positive : 1≤m/8 := by omega
  have room : 2*(m/8-1)+1≤m := by omega
  unfold AdaptiveTwoCutExecutable.separation separatorCheck
  by_cases active : 2≤t ∧ t≤29 ∧ 4*(m/8)<3*t+4
  · simp only [if_pos active,interval_matches positive room,OddAdaptiveTwoCutFrontier.degreeAfter,lowEnd]
  simp only [if_neg active]

theorem rows_checked {m : Nat} (large : 128≤m)
    (slices : ∀ i,i<AdaptiveTwoCutExecutable.blocks m → AdaptiveTwoCutExecutable.slice m i=true) :
    verify m=true := by
  unfold verify
  apply List.all_eq_true.mpr
  intro i inside
  have bound := List.mem_range.mp inside
  apply List.all_eq_true.mpr
  intro t inT
  rw [←row_matches (s := 4*m+1+i) (t := t) large]
  exact AdaptiveTwoCutExecutable.covers slices (by omega) (by omega) (List.mem_range.mp inT)

#print axioms rows_checked

end Erdos556External.AdaptiveTwoCutExecutableSound
