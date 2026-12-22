module
import all Erdos556External.AdaptiveCutEndpointCoverage
import all Erdos556External.OddAdaptiveTwoCutFrontier

/-! Christian Hissibini, private. Reflect only the endpoint budgets of
the intervals that can fail the geometric conditions. The mathematical
coverage theorem transports the verified Boolean rows to every real size. -/
namespace Erdos556External.AdaptiveTwoCutChecker

open AdaptiveCutCaps AdaptiveCutEndpointCoverage OddAdaptiveTwoCutFrontier
set_option autoImplicit false

def lowEnd (s t d : Nat) : Nat :=
  max (s-t-3*(d+1)) (max ((s-t+4)/4) ((s-t+5-2*d)/2))

def intervalCheck (m C s t lo hi : Nat) : Bool :=
  (endpoints m s t lo hi).all (fun a =>
    decide (lo≤a → a≤hi → cap m C (a+t)+cap m C (s-a)≤cap m C s))

def separatorCheck (m offset s t : Nat) : Bool :=
  if 2≤t ∧ t≤29 ∧ 4*offset<3*t+4 then
    let d := degreeAfter s offset t
    let lo := d+1
    let hi := (s-t)/2
    intervalCheck m (offset-1) s t lo (min hi (lowEnd s t d)) &&
      intervalCheck m (offset-1) s t (max lo (2*d-1)) hi
  else true

def verify (m : Nat) : Bool :=
  (List.range (4*m+1)).all fun i =>
    (List.range 30).all fun t => separatorCheck m (m/8) (4*m+1+i) t

private theorem interval_sound {m C s t lo hi a : Nat} (room : 2*C+1≤m)
    (base : 4*m≤s) (fits : hi+t≤s)
    (check : intervalCheck m C s t lo hi=true) (lower : lo≤a) (upper : a≤hi) :
    cap m C (a+t)+cap m C (s-a)≤cap m C s := by
  apply check_interval room base fits lower upper
  intro z member lo' hi'
  unfold intervalCheck at check
  have exactCheck := List.all_eq_true.mp check z member
  exact (of_decide_eq_true exactCheck) lo' hi'

theorem checked_sizes {m s t a z : Nat} (large : 128≤m) (check : verify m=true)
    (sizeLow : 4*m+1≤s) (sizeHigh : s≤8*m+1)
    (two : 2≤t) (few : t≤29) (mass : a+z+t=s) (sorted : a≤z)
    (side : degreeAfter s (m/8) t+1≤a) :
    let d := degreeAfter s (m/8) t
    (a+2≤2*d ∧ z<3*(d+1) ∧ central z d≤a-2) ∨
      cap m (m/8-1) (a+t)+cap m (m/8-1) (z+t)≤cap m (m/8-1) s := by
  dsimp only
  let b := m/8
  let d := degreeAfter s b t
  let lo := d+1
  let hi := (s-t)/2
  change lo≤a at side
  have upper : a≤hi := by dsimp only [hi];omega
  have n : s=4*m+1+(s-(4*m+1)) := by omega
  have R : s-(4*m+1)∈List.range (4*m+1) := by rw [List.mem_range];omega
  unfold verify at check
  have atIndex := List.all_eq_true.mp check (s-(4*m+1)) R
  change (List.range 30).all (fun t => separatorCheck m b (4*m+1+(s-(4*m+1))) t)=true at atIndex
  rw [←n] at atIndex
  have row : separatorCheck m b s t=true :=
    List.all_eq_true.mp atIndex t (List.mem_range.mpr (by omega))
  have minB : 16≤b := by dsimp only [b];omega
  by_cases ordinary : 3*t+4≤4*b
  · exact Or.inl (easy_margins (by omega) (by omega) sizeLow few mass sorted side ordinary)
  by_cases good : a+2≤2*d ∧ z<3*(d+1) ∧ central z d≤a-2
  · exact Or.inl good
  right
  have tested : 2≤t ∧ t≤29 ∧ 4*b<3*t+4 := ⟨two,few,by omega⟩
  unfold separatorCheck at row
  rw [if_pos tested] at row
  change (intervalCheck m (b-1) s t lo (min hi (lowEnd s t d)) &&
      intervalCheck m (b-1) s t (max lo (2*d-1)) hi)=true at row
  obtain ⟨lowPass,highPass⟩ := Bool.and_eq_true_iff.mp row
  have room : 2*(b-1)+1≤m := by dsimp only [b];omega
  have reserve : hi+t≤s := by dsimp only [hi];omega
  have failures := (precise_failures mass (by dsimp only [lo,d,degreeAfter] at side;omega)).mp good
  rw [show z+t=s-a by omega]
  rcases failures with largeA | smallA | smallA | smallA
  · exact interval_sound room (by omega) reserve highPass (by omega) upper
  all_goals
    apply interval_sound room (by omega) (by omega : min hi (lowEnd s t d)+t≤s) lowPass side
    unfold lowEnd
    omega

#print axioms checked_sizes

end Erdos556External.AdaptiveTwoCutChecker
