module
import all Erdos556External.AdaptiveTwoCutExecutable

/-! Christian Hissibini, private candidate. Compute the two separator
checks at the exact odd ramp without loading graph modules. The bridge
compares these rows with the checkers consumed by the graph proof. -/
namespace Erdos556External.Odd112SeparatorExecutable

open AdaptiveTwoCutExecutable (chooseTwo)
set_option autoImplicit false

def offset (m : Nat) : Nat := max 14 (m/8)

def capCheck (m s t lo hi saved : Nat) : Bool :=
  [lo,hi,2*m-t,4*m-t,s-2*m,s-4*m].all fun a =>
    let f := AdaptiveTwoCutExecutable.cap m (offset m)
    if lo≤a ∧ a≤hi then decide (f (a+t)+f (s-a)≤f s+saved)
    else true

def credited (m s t lo hi : Nat) : Bool :=
  let ordinary := 2*m-t
  let special := 2*m+1-t
  capCheck m s t lo (min hi ordinary) (chooseTwo t) &&
    (capCheck m s t (max lo special) (min hi special) (chooseTwo t-(2*m-1)) &&
      capCheck m s t (max lo (special+1)) hi 0)

def interval (m s t lo hi : Nat) : Bool :=
  if s=4*m+1 ∧ 27≤t ∧ t≤29 then
    let first := max (2*m-27) (2*m+2-t)
    credited m s t lo (min hi (first-1)) &&
      credited m s t (max lo (2*m-24)) hi
  else credited m s t lo hi

def two (m s t : Nat) : Bool :=
  if 2≤t ∧ t≤29 ∧ 4*(offset m)<3*t+4 then
    let d := (s+3)/4+offset m-t
    let lo := d+1
    let hi := (s-t)/2
    let lowEnd := max (s-t-3*(d+1)) (max ((s-t+4)/4) ((s-t+5-2*d)/2))
    interval m s t lo (min hi lowEnd) &&
      interval m s t (max lo (2*d-1)) hi
  else true

def credit (m t r : Nat) : Nat :=
  if r≤2*m then chooseTwo t
  else if r=2*m+1 then chooseTwo t-(2*m-1)
  else 0

def anchors (m s : Nat) : List Nat := [(s+3)/4+offset m+1,2*m,2*m+1,2*m+2,4*m,s-1]

def threePoint (m s t x y : Nat) : Bool :=
  let lo := (s+3)/4+offset m+1
  let z := s+2*t-x-y
  if lo≤x ∧ x<s ∧ lo≤y ∧ y<s ∧ lo≤z ∧ z<s then
    let f := AdaptiveTwoCutExecutable.cap m (offset m)
    let κ := credit m t
    let saved := max (κ x+κ y) (max (κ x+κ z) (κ y+κ z))
    decide (f x+f y+f z≤f s+saved)
  else true

def three (m s t : Nat) : Bool :=
  (anchors m s).all fun x => (anchors m s).all fun y => threePoint m s t x y

def checkTwo (m : Nat) : Bool :=
  (List.range (4*m+1)).all fun i => (List.range 30).all fun t => two m (4*m+1+i) t

def checkThree (m : Nat) : Bool :=
  (List.range (4*m+1)).all fun i => (List.range 31).all fun t => three m (4*m+1+i) t

end Erdos556External.Odd112SeparatorExecutable
