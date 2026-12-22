module
import Lean.Elab.Tactic.Omega

/-! Christian Hissibini, private. Executable arithmetic for the
adaptive two-cut certificate. The graph-free representation uses only
natural arithmetic. A separate theorem connects this with the actual
extremal graph bounds. -/
namespace Erdos556External.AdaptiveTwoCutExecutable

set_option autoImplicit false

def chooseTwo (n : Nat) : Nat := n*(n-1)/2

def cap (m offset s : Nat) : Nat :=
  if s≤2*m then chooseTwo s
  else if s≤4*m then chooseTwo (2*m)+chooseTwo (s-2*m+1)
  else
    let d := s-4*m
    let q := d/4
    let r := d%4
    4*m*m+(m+offset-1)*d+(2*q+r)*(q+1)

def interval (m offset s t low high : Nat) : Bool :=
  [low,high,2*m-t,4*m-t,s-2*m,s-4*m].all fun a =>
    if low≤a ∧ a≤high then decide (cap m offset (a+t)+cap m offset (s-a)≤cap m offset s)
    else true

def separation (m s t : Nat) : Bool :=
  let b := m/8
  if 2≤t ∧ t≤29 ∧ 4*b<3*t+4 then
    let d := (s+3)/4+b-t
    let low := d+1
    let high := (s-t)/2
    let prefixEnd := max (s-t-3*(d+1)) (max ((s-t+4)/4) ((s-t+5-2*d)/2))
    interval m b s t low (min high prefixEnd) && interval m b s t (max low (2*d-1)) high
  else true

def blockSize : Nat := 32

def blocks (m : Nat) : Nat := (4*m+1+blockSize-1)/blockSize

def firstActive (m : Nat) : Nat := max 2 ((4*(m/8)-4)/3+1)

def slice (m i : Nat) : Bool :=
  (List.range blockSize).all fun j =>
    let r := blockSize*i+j
    if r<4*m+1 then
      (List.range (30-firstActive m)).all fun k => separation m (4*m+1+r) (firstActive m+k)
    else true

theorem covers {m : Nat} (ticks : ∀ i,i<blocks m → slice m i=true)
    {s t : Nat} (lower : 4*m+1≤s) (upper : s≤8*m+1) (short : t<30) :
    separation m s t=true := by
  by_cases inactive : ¬firstActive m≤t
  · unfold firstActive at inactive
    have noRow : ¬(2≤t ∧ t≤29 ∧ 4*(m/8)<3*t+4) := by omega
    simp only [separation,if_neg noRow]
  have active : firstActive m≤t := Classical.byContradiction inactive
  let r := s-(4*m+1)
  let i := r/blockSize
  let j := r%blockSize
  have within : r<4*m+1 := by dsimp only [r];omega
  have jRoom : j<blockSize := by dsimp only [blockSize,j];omega
  have shape : r=blockSize*i+j := by dsimp only [blockSize,i,j];omega
  have iRoom : i<blocks m := by dsimp only [blocks,blockSize,i] at *;omega
  have check := ticks i iRoom
  unfold slice at check
  have values := List.all_eq_true.mp check j (List.mem_range.mpr jRoom)
  dsimp only at values
  rw [←shape,if_pos within] at values
  have index : t-firstActive m<30-firstActive m := by omega
  have atT := List.all_eq_true.mp values (t-firstActive m) (List.mem_range.mpr index)
  have shifted : 4*m+1+r=s := by dsimp only [r];omega
  rwa [shifted,show firstActive m+(t-firstActive m)=t by omega] at atT

#print axioms covers

end Erdos556External.AdaptiveTwoCutExecutable
