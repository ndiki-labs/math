module
public meta import Lean.PrivateName
import all Erdos556External.AdaptiveTwoCutChecker
import all Erdos556External.AdaptiveTwoCutExecutableSound
import Lean

/-! Christian Hissibini, private. In the five short adaptive orders,
the ordinary cut budget has one exceptional shape. All other checks
are still at endpoints of the convex cells, with that point removed
from the two test intervals. -/
namespace Erdos556External.Odd123TwoCutCheck

open AdaptiveCutCaps AdaptiveTwoCutChecker OddAdaptiveTwoCutFrontier
set_option autoImplicit false

def exceptional (m s t a : Nat) : Prop := s=4*m+1 ∧ t=29 ∧ a=2*m-27

def interval (m s t lo hi : Nat) : Bool :=
  let b := m/8
  if s=4*m+1 ∧ t=29 then
    AdaptiveTwoCutExecutable.interval m b s t lo (min hi (2*m-28)) &&
    AdaptiveTwoCutExecutable.interval m b s t (max lo (2*m-26)) hi
  else AdaptiveTwoCutExecutable.interval m b s t lo hi

def row (m s t : Nat) : Bool :=
  if 2≤t ∧ t≤29 ∧ 4*(m/8)<3*t+4 then
    let d := degreeAfter s (m/8) t
    let lo := d+1
    let hi := (s-t)/2
    interval m s t lo (min hi (lowEnd s t d)) &&
      interval m s t (max lo (2*d-1)) hi
  else true

def verify (m : Nat) : Bool :=
  (List.range (4*m+1)).all fun i=>(List.range 30).all fun t=>row m (4*m+1+i) t

macro "intervalFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.AdaptiveTwoCutChecker name.getId))

private theorem interval_sound {m s t a lo hi : Nat} (large : 123≤m)
    (base : 4*m≤s) (room : hi+t≤s) (test : interval m s t lo hi=true)
    (lower : lo≤a) (upper : a≤hi) (ordinary : ¬exceptional m s t a) :
    cap m (m/8-1) (a+t)+cap m (m/8-1) (s-a)≤cap m (m/8-1) s := by
  have fits : 2*(m/8-1)+1≤m := by omega
  have positive : 1≤m/8 := by omega
  by_cases special : s=4*m+1 ∧ t=29
  · have concrete := test
    simp only [interval,if_pos special,AdaptiveTwoCutExecutableSound.interval_matches positive fits]
      at concrete
    have split := Bool.and_eq_true_iff.mp concrete
    have unequal : a≠2*m-27 := fun same=>ordinary ⟨special.1,special.2,same⟩
    by_cases left : a<2*m-27
    · apply (intervalFact% Erdos556External.AdaptiveTwoCutChecker.interval_sound)
        fits base (by have h:=min_le_left hi (2*m-28);omega) split.1 lower
      exact le_min upper (by omega)
    exact (intervalFact% Erdos556External.AdaptiveTwoCutChecker.interval_sound)
      fits base room split.2 (max_le_iff.mpr ⟨lower,by omega⟩) upper
  exact (intervalFact% Erdos556External.AdaptiveTwoCutChecker.interval_sound)
    fits base room (by simpa only [interval,if_neg special,
      AdaptiveTwoCutExecutableSound.interval_matches positive fits] using test) lower upper

theorem checked_sizes {m s t a z : Nat} (large : 123≤m) (checked : verify m=true)
    (sizeLow : 4*m+1≤s) (sizeHigh : s≤8*m+1)
    (two : 2≤t) (few : t≤29) (mass : a+z+t=s) (sorted : a≤z)
    (side : degreeAfter s (m/8) t+1≤a) :
    let d := degreeAfter s (m/8) t
    (a+2≤2*d ∧ z<3*(d+1) ∧ central z d≤a-2) ∨ exceptional m s t a ∨
      cap m (m/8-1) (a+t)+cap m (m/8-1) (z+t)≤cap m (m/8-1) s := by
  dsimp only
  let b := m/8
  let d := degreeAfter s b t
  let lo := d+1
  let hi := (s-t)/2
  change lo≤a at side
  have upper : a≤hi := by dsimp only [hi];omega
  have floor : 15≤b := by dsimp only [b];omega
  by_cases base : 3*t+4≤4*b
  · exact Or.inl (easy_margins (by omega) (by omega) sizeLow few mass sorted side base)
  by_cases good : a+2≤2*d ∧ z<3*(d+1) ∧ central z d≤a-2
  · exact Or.inl good
  by_cases special : exceptional m s t a
  · exact Or.inr (Or.inl special)
  right
  right
  have index : s-(4*m+1)∈List.range (4*m+1) := List.mem_range.mpr (by omega)
  unfold verify at checked
  have atS := List.all_eq_true.mp checked (s-(4*m+1)) index
  have concrete : row m s t=true := by
    have found := List.all_eq_true.mp atS t (List.mem_range.mpr (by omega))
    simpa only [show 4*m+1+(s-(4*m+1))=s by omega] using found
  unfold row at concrete
  rw [if_pos (show 2≤t ∧ t≤29 ∧ 4*b<3*t+4 from ⟨two,few,by omega⟩)] at concrete
  change (interval m s t lo (min hi (lowEnd s t d)) && interval m s t (max lo (2*d-1)) hi)=true
    at concrete
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp concrete
  have reserve : hi+t≤s := by dsimp only [hi];omega
  have failures := (precise_failures mass (by dsimp only [lo,d,degreeAfter] at side;omega)).mp good
  rw [show z+t=s-a by omega]
  rcases failures with high | low | low | low
  · exact interval_sound large (by omega) reserve right (by omega) upper special
  all_goals
    apply interval_sound large (by omega) (by have h := min_le_left hi (lowEnd s t d);omega)
      left side ?_ special
    unfold lowEnd
    omega

#print axioms checked_sizes

end Erdos556External.Odd123TwoCutCheck
