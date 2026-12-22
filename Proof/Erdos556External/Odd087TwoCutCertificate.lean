module
import all Erdos556External.Odd112CreditFormula
import all Erdos556External.AdaptiveTwoCutExecutableSound

/-! Christian Hissibini, private. The true two-part budget, including
the extra low interval where a prescribed right length exceeds the
guaranteed internal degree. The first two ramp rows retain the cleaning branch. -/
namespace Erdos556External.Odd087TwoCutCertificate

open AdaptiveCutCaps AdaptiveCutEndpointCoverage AdaptiveTwoCutExecutableSound
open OddAdaptiveTwoCutFrontier Odd112CreditFormula
open AdaptiveTwoCutChecker (lowEnd)
set_option autoImplicit false

def exceptionalRange (m s t : Nat) : Option (Nat×Nat) :=
  if s=4*m+1 ∧ 24≤t ∧ t≤29 then some (max (2*m-27) (2*m+2-t),2*m-20)
  else if s=4*m+2 ∧ 27≤t ∧ t≤29 then some (max (2*m-27) (2*m+2-t),2*m-25)
  else none

def exceptional (m s t a : Nat) : Prop :=
  ∃ lo hi,exceptionalRange m s t=some (lo,hi) ∧ lo≤a ∧ a≤hi

theorem exceptional_shapes {m s t a : Nat} (large : 87≤m) (found : exceptional m s t a) :
    2*m+2≤a+t ∧
    ((s=4*m+1 ∧ 24≤t ∧ t≤29 ∧ 2*m-27≤a ∧ a≤2*m-20) ∨
      (s=4*m+2 ∧ 27≤t ∧ t≤29 ∧ 2*m-27≤a ∧ a≤2*m-25)) := by
  obtain ⟨lo,hi,row,lower,upper⟩ := found
  unfold exceptionalRange at row
  split at row
  · rename_i head
    have bounds := Option.some.inj row
    have floor := congrArg Prod.fst bounds
    have roof := congrArg Prod.snd bounds
    change max (2*m-27) (2*m+2-t)=lo at floor
    change 2*m-20=hi at roof
    rw [←floor] at lower
    rw [←roof] at upper
    have both := Nat.max_le.mp lower
    exact ⟨by omega,Or.inl ⟨head.1,head.2.1,head.2.2,both.1,upper⟩⟩
  split at row
  · rename_i head
    have bounds := Option.some.inj row
    have floor := congrArg Prod.fst bounds
    have roof := congrArg Prod.snd bounds
    change max (2*m-27) (2*m+2-t)=lo at floor
    change 2*m-25=hi at roof
    rw [←floor] at lower
    rw [←roof] at upper
    have both := Nat.max_le.mp lower
    exact ⟨by omega,Or.inr ⟨head.1,head.2.1,head.2.2,both.1,upper⟩⟩
  contradiction

def capCheck (m s t lo hi saved : Nat) : Bool :=
  (endpoints m s t lo hi).all fun a=>
    let f := AdaptiveTwoCutExecutable.cap m 11
    if lo≤a ∧ a≤hi then decide (f (a+t)+f (s-a)≤f s+saved)
    else true

def credited (m s t lo hi : Nat) : Bool :=
  let ordinary := 2*m-t
  let special := 2*m+1-t
  capCheck m s t lo (min hi ordinary) (Nat.choose t 2) &&
    (capCheck m s t (max lo special) (min hi special) (Nat.choose t 2-(2*m-1)) &&
      capCheck m s t (max lo (special+1)) hi 0)

def interval (m s t lo hi : Nat) : Bool :=
  match exceptionalRange m s t with
  | none => credited m s t lo hi
  | some (first,last) =>
    credited m s t lo (min hi (first-1)) &&
      credited m s t (max lo (last+1)) hi

def row (m s t : Nat) : Bool :=
  if 2≤t ∧ t≤29 then
    let d := degreeAfter s 11 t
    let lo := d+1
    let hi := (s-t)/2
    interval m s t lo (min hi (lowEnd s t d)) &&
      (interval m s t (max lo (2*d-1)) hi &&
        interval m s t lo (min hi (2*m-3-d)))
  else true

def verify (m : Nat) : Bool :=
  (List.range (4*m+1)).all fun i=>(List.range 30).all fun t=>row m (4*m+1+i) t

private theorem cap_sound {m s t lo hi saved a : Nat} (large : 87≤m)
    (base : 4*m≤s) (fits : hi+t≤s) (checked : capCheck m s t lo hi saved=true)
    (low : lo≤a) (high : a≤hi) :
    cap m 10 (a+t)+cap m 10 (s-a)≤cap m 10 s+saved := by
  have positive : 1≤11 := by omega
  have room : 2*10+1≤m := by omega
  apply check_interval room base fits low high
  intro v member loV hiV
  unfold capCheck at checked
  have result := List.all_eq_true.mp checked v member
  rw [if_pos (show lo≤v ∧ v≤hi from ⟨loV,hiV⟩)] at result
  have count := of_decide_eq_true result
  simpa only [cap_matches positive room] using count

private theorem credited_sound {m s t lo hi a : Nat} (large : 87≤m) (base : 4*m≤s)
    (few : t≤29) (fits : hi+t≤s) (checked : credited m s t lo hi=true)
    (low : lo≤a) (high : a≤hi) :
    cap m 10 (a+t)+cap m 10 (s-a)≤cap m 10 s+formula m t (a+t) := by
  unfold credited at checked
  obtain ⟨first,remaining⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨single,last⟩ := Bool.and_eq_true_iff.mp remaining
  by_cases small : a+t≤2*m
  · rw [formula,if_pos small]
    exact cap_sound large base (by have h:=min_le_left hi (2*m-t);omega) first low
      (Nat.le_min.mpr ⟨high,by omega⟩)
  by_cases edge : a+t=2*m+1
  · rw [formula,if_neg small,if_pos edge]
    exact cap_sound large base (by have h:=min_le_left hi (2*m+1-t);omega) single
      (Nat.max_le.mpr ⟨low,by omega⟩) (Nat.le_min.mpr ⟨high,by omega⟩)
  rw [formula,if_neg small,if_neg edge]
  exact cap_sound large base fits last (Nat.max_le.mpr ⟨low,by omega⟩) high

private theorem interval_sound {m s t lo hi a : Nat} (large : 87≤m) (base : 4*m≤s)
    (few : t≤29) (fits : hi+t≤s) (checked : interval m s t lo hi=true)
    (low : lo≤a) (high : a≤hi) (ordinary : ¬exceptional m s t a) :
    cap m 10 (a+t)+cap m 10 (s-a)≤cap m 10 s+formula m t (a+t) := by
  unfold interval at checked
  cases which : exceptionalRange m s t with
  | none =>
    simp only [which] at checked
    exact credited_sound large base few fits checked low high
  | some range =>
    obtain ⟨first,last⟩ := range
    simp only [which] at checked
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp checked
    by_cases below : a<first
    · exact credited_sound large base few (by have h:=min_le_left hi (first-1);omega)
        left low (Nat.le_min.mpr ⟨high,by omega⟩)
    have above : last+1≤a := by
      by_contra! no
      exact ordinary ⟨first,last,which,by omega,by omega⟩
    exact credited_sound large base few fits right (Nat.max_le.mpr ⟨low,above⟩) high

theorem checked_sizes {m s t a z : Nat} (large : 87≤m) (checked : verify m=true)
    (sizeLow : 4*m+1≤s) (sizeHigh : s≤8*m+1)
    (two : 2≤t) (few : t≤29) (mass : a+z+t=s) (sorted : a≤z)
    (side : degreeAfter s 11 t+1≤a) :
    let d := degreeAfter s 11 t
    (a+2≤2*d ∧ z<3*(d+1) ∧ central z d≤a-2 ∧ lowerPath m a≤d) ∨ exceptional m s t a ∨
      cap m 10 (a+t)+cap m 10 (z+t)≤cap m 10 s+formula m t (a+t) := by
  dsimp only
  let d := degreeAfter s 11 t
  let lo := d+1
  let hi := (s-t)/2
  change lo≤a at side
  have upper : a≤hi := by dsimp only [hi];omega
  have dPositive : 2≤d := by dsimp only [d,degreeAfter];omega
  by_cases special : exceptional m s t a
  · exact Or.inr (Or.inl special)
  by_cases fits : a+2≤2*d ∧ z<3*(d+1) ∧ central z d≤a-2 ∧ lowerPath m a≤d
  · exact Or.inl fits
  right
  right
  have index : s-(4*m+1)∈List.range (4*m+1) := List.mem_range.mpr (by omega)
  unfold verify at checked
  have atS := List.all_eq_true.mp checked (s-(4*m+1)) index
  have concrete : row m s t=true := by
    have found := List.all_eq_true.mp atS t (List.mem_range.mpr (by omega))
    simpa only [show 4*m+1+(s-(4*m+1))=s by omega] using found
  unfold row at concrete
  rw [if_pos (show 2≤t ∧ t≤29 from ⟨two,few⟩)] at concrete
  change (interval m s t lo (min hi (lowEnd s t d)) &&
      (interval m s t (max lo (2*d-1)) hi &&
        interval m s t lo (min hi (2*m-3-d))))=true at concrete
  obtain ⟨left,rest⟩ := Bool.and_eq_true_iff.mp concrete
  obtain ⟨right,rooted⟩ := Bool.and_eq_true_iff.mp rest
  have reserve : hi+t≤s := by dsimp only [hi];omega
  rw [show z+t=s-a by omega]
  by_cases geometry : a+2≤2*d ∧ z<3*(d+1) ∧ central z d≤a-2
  · refine interval_sound large (by omega) few (by have h:=min_le_left hi (2*m-3-d);omega)
      rooted side (Nat.le_min.mpr ⟨upper,?_⟩) special
    have tooFar : ¬lowerPath m a≤d := fun found=>fits ⟨geometry.1,geometry.2.1,geometry.2.2,found⟩
    unfold lowerPath at tooFar
    omega
  have failures := (precise_failures mass (by dsimp only [lo,d,degreeAfter] at side;omega)).mp geometry
  rcases failures with high | low | low | low
  · exact interval_sound large (by omega) few reserve right (by omega) upper special
  all_goals
    apply interval_sound large (by omega) few (by have h:=min_le_left hi (lowEnd s t d);omega)
      left side ?_ special
    unfold lowEnd
    omega

#print axioms checked_sizes

end Erdos556External.Odd087TwoCutCertificate
