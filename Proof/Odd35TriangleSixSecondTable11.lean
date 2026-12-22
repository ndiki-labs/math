module
import all Odd35TriangleSixCertificates11

namespace Erdos556External.Odd35TriangleSixSecondTable11
open Odd35TriangleSixCertificates11
set_option autoImplicit false
set_option maxHeartbeats 3500000

def path (i j : Nat) : Bool := decide (i<7 ∧ j<7 ∧ (i+1=j ∨ j+1=i))
def oneFan (a endpoint i j : Nat) : Bool :=
  (decide (i=endpoint ∧ j<7) && Nat.testBit a j) ||
    (decide (j=endpoint ∧ i<7) && Nat.testBit a i)
def base (a b : Nat) {n : Nat} (i j : Fin n) : Bool :=
  path i.val j.val || oneFan a 7 i.val j.val || oneFan b 8 i.val j.val
def shapeList (a : Nat) := (List.range 7).filter (Nat.testBit a)
def permission (a b h : Nat) (i j t : Fin 9) : Bool :=
  decide ((shapeList a).length+(shapeList b).length=6 ∧ i.val=h+1 ∧ j.val=h+2 ∧ t.val<7)
def allowedShape (a : Nat) : Bool :=
  decide (2≤(shapeList a).length) &&
    (List.range 6).all (fun i=>!(Nat.testBit a i && Nat.testBit a (i+1)))
def enoughShape (a b h : Nat) : Bool :=
  decide (6≤(shapeList a).length+(shapeList b).length) &&
    decide (2≤((List.range 4).filter (fun i=>Nat.testBit a (h+i) && Nat.testBit b (h+i))).length)

structure Shift where
  h : Fin 4
  source : Fin 7
  first : Fin 4
  last : Fin 4
  close : Fin 4→Certificate 10

def row (h : Fin 4) (r : Fin 4) : Fin 10 :=
  [7,8,⟨h.val+1,by omega⟩,⟨h.val+2,by omega⟩][r.val]

def checkShift (a b : Nat) (T : Shift) : Bool :=
  decide (T.first.val+1<T.last.val) &&
  (Nat.testBit a (T.h.val+T.first.val) && Nat.testBit a (T.h.val+T.last.val)) &&
  (Nat.testBit b (T.h.val+T.first.val) && Nat.testBit b (T.h.val+T.last.val)) &&
  decide (6<(shapeList a).length+(shapeList b).length → T.source.val%2=1) &&
  (List.finRange 4).all (fun r=>check (n:=3) (augment (augment (base a b) (T.source.castAdd 3) 9)
    (row T.h r) 9) (fun _ _ _=>false) (T.close r))

private def shiftWitness : Nat→Nat→Shift
  | 5,85 => ⟨0,3,0,2,fun r=>[.detour2 (fun i=>[0,1,2,7,9,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,3,9,8,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,3,2,8,4,5,6][i.val]),.triangle 2 3 9][r.val]⟩
  | 20,85 => ⟨1,1,1,3,fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,7,4,5,6][i.val]),.triangle 1 2 9,.detour2 (fun i=>[0,1,9,3,4,7,2,8,6][i.val])][r.val]⟩
  | 21,21 => ⟨0,3,0,2,fun r=>[.detour2 (fun i=>[0,1,2,7,9,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,3,9,8,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val]),.triangle 2 3 9][r.val]⟩
  | 21,69 => ⟨0,3,0,2,fun r=>[.detour2 (fun i=>[0,1,2,7,9,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,7,4,3,9,8,6][i.val]),.detour2 (fun i=>[0,1,9,3,4,7,2,8,6][i.val]),.triangle 2 3 9][r.val]⟩
  | 21,84 => ⟨1,1,1,3,fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,7,4,5,6][i.val]),.triangle 1 2 9,.detour2 (fun i=>[0,1,9,3,4,7,2,8,6][i.val])][r.val]⟩
  | 21,85 => ⟨0,3,0,2,fun r=>[.detour2 (fun i=>[0,1,2,7,9,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,7,4,3,9,8,6][i.val]),.detour2 (fun i=>[0,1,9,3,4,7,2,8,6][i.val]),.triangle 2 3 9][r.val]⟩
  | 42,42 => ⟨0,0,1,3,fun r=>[.detour2 (fun i=>[0,9,7,3,2,1,8,5,6][i.val]),.detour2 (fun i=>[0,9,8,3,2,1,7,5,6][i.val]),.triangle 0 1 9,.detour2 (fun i=>[0,9,2,1,8,3,4,5,6][i.val])][r.val]⟩
  | 69,21 => ⟨0,3,0,2,fun r=>[.detour2 (fun i=>[0,1,2,7,9,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,3,9,8,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,3,4,8,2,7,6][i.val]),.triangle 2 3 9][r.val]⟩
  | 69,69 => ⟨0,3,0,2,fun r=>[.detour2 (fun i=>[0,1,2,7,9,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,8,9,3,4,5,6][i.val]),.detour2 (fun i=>[0,7,2,1,9,3,4,5,6][i.val]),.triangle 2 3 9][r.val]⟩
  | 69,85 => ⟨0,3,0,2,fun r=>[.detour2 (fun i=>[0,1,2,7,9,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,3,9,8,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,3,4,8,2,7,6][i.val]),.triangle 2 3 9][r.val]⟩
  | 80,85 => ⟨3,1,1,3,fun r=>[.detour2 (fun i=>[0,1,9,7,4,3,2,8,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,2,8,6][i.val]),.detour2 (fun i=>[0,1,9,5,4,3,2,8,6][i.val])][r.val]⟩
  | 81,81 => ⟨3,3,1,3,fun r=>[.detour2 (fun i=>[0,1,2,3,9,7,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,3,9,8,4,5,6][i.val]),.triangle 3 4 9,.detour2 (fun i=>[0,1,2,3,9,5,4,8,6][i.val])][r.val]⟩
  | 81,84 => ⟨3,1,1,3,fun r=>[.detour2 (fun i=>[0,1,9,7,4,3,2,8,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,2,8,6][i.val]),.detour2 (fun i=>[0,1,9,5,4,3,2,8,6][i.val])][r.val]⟩
  | 81,85 => ⟨3,1,1,3,fun r=>[.detour2 (fun i=>[0,1,9,7,4,3,2,8,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,2,8,6][i.val]),.detour2 (fun i=>[0,1,9,5,4,3,2,8,6][i.val])][r.val]⟩
  | 84,21 => ⟨1,1,1,3,fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,4,3,2,7,6][i.val]),.triangle 1 2 9,.detour2 (fun i=>[0,1,9,3,4,8,2,7,6][i.val])][r.val]⟩
  | 84,81 => ⟨3,1,1,3,fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,4,3,2,7,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,2,7,6][i.val]),.detour2 (fun i=>[0,1,9,5,4,3,2,7,6][i.val])][r.val]⟩
  | 84,84 => ⟨1,1,1,3,fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,4,3,2,7,6][i.val]),.triangle 1 2 9,.detour2 (fun i=>[0,1,9,3,4,8,2,7,6][i.val])][r.val]⟩
  | 84,85 => ⟨1,1,1,3,fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,4,3,2,7,6][i.val]),.triangle 1 2 9,.detour2 (fun i=>[0,1,9,3,4,8,2,7,6][i.val])][r.val]⟩
  | 85,5 => ⟨0,3,0,2,fun r=>[.detour2 (fun i=>[0,1,2,7,9,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,8,9,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val]),.triangle 2 3 9][r.val]⟩
  | 85,20 => ⟨1,1,1,3,fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,4,3,2,7,6][i.val]),.triangle 1 2 9,.detour2 (fun i=>[0,1,9,3,4,8,2,7,6][i.val])][r.val]⟩
  | 85,21 => ⟨0,3,0,2,fun r=>[.detour2 (fun i=>[0,1,2,7,9,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,3,9,8,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,3,4,8,2,7,6][i.val]),.triangle 2 3 9][r.val]⟩
  | 85,69 => ⟨0,3,0,2,fun r=>[.detour2 (fun i=>[0,1,2,7,9,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,7,4,3,9,8,6][i.val]),.detour2 (fun i=>[0,1,9,3,4,7,2,8,6][i.val]),.triangle 2 3 9][r.val]⟩
  | 85,80 => ⟨3,1,1,3,fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,4,3,2,7,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,2,7,6][i.val]),.detour2 (fun i=>[0,1,9,5,4,3,2,7,6][i.val])][r.val]⟩
  | 85,81 => ⟨3,1,1,3,fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,4,3,2,7,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,2,7,6][i.val]),.detour2 (fun i=>[0,1,9,5,4,3,2,7,6][i.val])][r.val]⟩
  | 85,84 => ⟨1,1,1,3,fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,4,3,2,7,6][i.val]),.triangle 1 2 9,.detour2 (fun i=>[0,1,9,3,4,8,2,7,6][i.val])][r.val]⟩
  | 85,85 => ⟨0,3,0,2,fun r=>[.detour2 (fun i=>[0,1,2,7,9,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,7,4,3,9,8,6][i.val]),.detour2 (fun i=>[0,1,9,3,4,8,2,7,6][i.val]),.triangle 2 3 9][r.val]⟩
  | _,_ => ⟨0,0,0,0,fun _=>.failure⟩

inductive Result where
  | impossible (cert : Certificate 9)
  | shifted (witness : Shift)

def data : Nat→Nat→Nat→Result
  | 5,85,0 => .shifted (shiftWitness 5 85)
  | 20,85,1 => .shifted (shiftWitness 20 85)
  | 20,85,2 => .shifted (shiftWitness 20 85)
  | 21,21,0 => .shifted (shiftWitness 21 21)
  | 21,21,1 => .shifted (shiftWitness 21 21)
  | 21,21,2 => .shifted (shiftWitness 21 21)
  | 21,37,0 => .impossible (.detour1 (fun i=>[0,7,4,3,2,8,5,6][i.val]))
  | 21,69,0 => .shifted (shiftWitness 21 69)
  | 21,84,1 => .shifted (shiftWitness 21 84)
  | 21,84,2 => .shifted (shiftWitness 21 84)
  | 21,85,0 => .shifted (shiftWitness 21 85)
  | 21,85,1 => .shifted (shiftWitness 21 85)
  | 21,85,2 => .shifted (shiftWitness 21 85)
  | 37,21,0 => .impossible (.detour1 (fun i=>[0,8,4,3,2,7,5,6][i.val]))
  | 37,37,0 => .impossible (.split 1 2 4 (.detour1 (fun i=>[0,1,4,3,2,7,5,6][i.val])) (.triangle 2 3 4))
  | 37,37,2 => .impossible (.split 3 4 0 (.split 3 4 1 (.triangle 0 1 3) (.detour1 (fun i=>[0,1,4,3,2,7,5,6][i.val]))) (.split 3 4 1 (.triangle 1 2 3) (.triangle 0 1 4)))
  | 37,69,0 => .impossible (.detour1 (fun i=>[0,7,5,4,3,2,8,6][i.val]))
  | 37,85,0 => .impossible (.detour1 (fun i=>[0,1,2,7,5,4,8,6][i.val]))
  | 41,41,0 => .impossible (.split 1 2 4 (.detour1 (fun i=>[0,7,3,2,1,4,5,6][i.val])) (.triangle 2 3 4))
  | 41,41,2 => .impossible (.split 3 4 0 (.triangle 0 3 7) (.split 3 4 1 (.triangle 1 2 3) (.triangle 0 1 4)))
  | 41,41,3 => .impossible (.split 4 5 0 (.split 4 5 1 (.triangle 0 1 4) (.split 4 5 2 (.triangle 2 3 4) (.triangle 1 2 5))) (.triangle 0 5 7))
  | 41,42,2 => .impossible (.detour1 (fun i=>[0,7,3,2,1,8,5,6][i.val]))
  | 41,42,3 => .impossible (.detour1 (fun i=>[0,7,3,2,1,8,5,6][i.val]))
  | 41,73,0 => .impossible (.split 1 2 4 (.detour1 (fun i=>[0,1,4,5,7,3,8,6][i.val])) (.triangle 2 3 4))
  | 42,41,2 => .impossible (.detour1 (fun i=>[0,8,3,2,1,7,5,6][i.val]))
  | 42,41,3 => .impossible (.detour1 (fun i=>[0,8,3,2,1,7,5,6][i.val]))
  | 42,42,0 => .shifted (shiftWitness 42 42)
  | 42,42,1 => .shifted (shiftWitness 42 42)
  | 42,42,2 => .shifted (shiftWitness 42 42)
  | 42,42,3 => .shifted (shiftWitness 42 42)
  | 42,74,0 => .impossible (.detour1 (fun i=>[0,1,7,5,4,3,8,6][i.val]))
  | 42,74,1 => .impossible (.detour1 (fun i=>[0,1,7,5,4,3,8,6][i.val]))
  | 69,21,0 => .shifted (shiftWitness 69 21)
  | 69,37,0 => .impossible (.detour1 (fun i=>[0,8,5,4,3,2,7,6][i.val]))
  | 69,69,0 => .shifted (shiftWitness 69 69)
  | 69,85,0 => .shifted (shiftWitness 69 85)
  | 73,41,0 => .impossible (.split 1 2 4 (.detour1 (fun i=>[0,1,4,5,8,3,7,6][i.val])) (.triangle 2 3 4))
  | 73,73,0 => .impossible (.split 1 2 4 (.detour1 (fun i=>[0,7,3,2,1,4,5,6][i.val])) (.triangle 2 3 4))
  | 73,73,3 => .impossible (.split 4 5 0 (.split 4 5 1 (.triangle 0 1 4) (.detour1 (fun i=>[0,4,5,1,2,3,8,6][i.val]))) (.split 4 5 1 (.detour1 (fun i=>[0,7,3,2,1,4,5,6][i.val])) (.triangle 0 1 5)))
  | 73,74,3 => .impossible (.split 4 5 0 (.split 4 5 1 (.triangle 0 1 4) (.detour1 (fun i=>[0,7,3,4,5,1,8,6][i.val]))) (.detour1 (fun i=>[0,5,4,3,2,1,8,6][i.val])))
  | 74,42,0 => .impossible (.detour1 (fun i=>[0,1,8,5,4,3,7,6][i.val]))
  | 74,42,1 => .impossible (.detour1 (fun i=>[0,1,8,5,4,3,7,6][i.val]))
  | 74,73,3 => .impossible (.split 4 5 0 (.split 4 5 1 (.triangle 0 1 4) (.detour1 (fun i=>[0,4,5,1,2,3,8,6][i.val]))) (.detour1 (fun i=>[0,5,4,3,2,1,7,6][i.val])))
  | 74,74,0 => .impossible (.split 1 2 4 (.split 1 2 5 (.triangle 1 4 5) (.detour1 (fun i=>[0,1,2,5,4,3,8,6][i.val]))) (.triangle 2 3 4))
  | 74,74,1 => .impossible (.split 2 3 0 (.triangle 0 1 2) (.split 2 3 5 (.detour1 (fun i=>[0,1,2,5,4,3,8,6][i.val])) (.triangle 3 4 5)))
  | 74,74,3 => .impossible (.split 4 5 0 (.split 4 5 1 (.triangle 0 1 4) (.detour1 (fun i=>[0,4,5,1,2,3,8,6][i.val]))) (.detour1 (fun i=>[0,5,4,3,8,1,7,6][i.val])))
  | 80,85,3 => .shifted (shiftWitness 80 85)
  | 81,81,3 => .shifted (shiftWitness 81 81)
  | 81,82,3 => .impossible (.detour1 (fun i=>[0,7,4,3,2,1,8,6][i.val]))
  | 81,84,3 => .shifted (shiftWitness 81 84)
  | 81,85,3 => .shifted (shiftWitness 81 85)
  | 82,81,3 => .impossible (.detour1 (fun i=>[0,8,4,3,2,1,7,6][i.val]))
  | 82,82,1 => .impossible (.split 2 3 0 (.triangle 0 1 2) (.detour1 (fun i=>[0,3,2,1,8,4,5,6][i.val])))
  | 82,82,3 => .impossible (.split 4 5 0 (.split 4 5 1 (.triangle 0 1 4) (.split 4 5 2 (.triangle 2 3 4) (.triangle 1 2 5))) (.detour1 (fun i=>[0,5,4,3,2,1,8,6][i.val])))
  | 82,84,3 => .impossible (.detour1 (fun i=>[0,1,7,4,3,2,8,6][i.val]))
  | 82,85,3 => .impossible (.detour1 (fun i=>[0,1,7,4,3,2,8,6][i.val]))
  | 84,21,1 => .shifted (shiftWitness 84 21)
  | 84,21,2 => .shifted (shiftWitness 84 21)
  | 84,81,3 => .shifted (shiftWitness 84 81)
  | 84,82,3 => .impossible (.detour1 (fun i=>[0,1,8,4,3,2,7,6][i.val]))
  | 84,84,1 => .shifted (shiftWitness 84 84)
  | 84,84,2 => .shifted (shiftWitness 84 84)
  | 84,84,3 => .shifted (shiftWitness 84 84)
  | 84,85,1 => .shifted (shiftWitness 84 85)
  | 84,85,2 => .shifted (shiftWitness 84 85)
  | 84,85,3 => .shifted (shiftWitness 84 85)
  | 85,5,0 => .shifted (shiftWitness 85 5)
  | 85,20,1 => .shifted (shiftWitness 85 20)
  | 85,20,2 => .shifted (shiftWitness 85 20)
  | 85,21,0 => .shifted (shiftWitness 85 21)
  | 85,21,1 => .shifted (shiftWitness 85 21)
  | 85,21,2 => .shifted (shiftWitness 85 21)
  | 85,37,0 => .impossible (.detour1 (fun i=>[0,1,2,8,5,4,7,6][i.val]))
  | 85,69,0 => .shifted (shiftWitness 85 69)
  | 85,80,3 => .shifted (shiftWitness 85 80)
  | 85,81,3 => .shifted (shiftWitness 85 81)
  | 85,82,3 => .impossible (.detour1 (fun i=>[0,1,8,4,3,2,7,6][i.val]))
  | 85,84,1 => .shifted (shiftWitness 85 84)
  | 85,84,2 => .shifted (shiftWitness 85 84)
  | 85,84,3 => .shifted (shiftWitness 85 84)
  | 85,85,0 => .shifted (shiftWitness 85 85)
  | 85,85,1 => .shifted (shiftWitness 85 85)
  | 85,85,2 => .shifted (shiftWitness 85 85)
  | 85,85,3 => .shifted (shiftWitness 85 85)
  | _,_,_ => .impossible .failure

def verified (a b h : Nat) : Bool :=
  match data a b h with
  | .impossible cert => check (n:=2) (base a b) (permission a b h) cert
  | .shifted witness => checkShift a b witness

private def shapes := (List.range 128).filter allowedShape

private theorem audit :
    shapes.all (fun a=>shapes.all (fun b=>(List.range 4).all
      (fun h=>if enoughShape a b h then verified a b h else true)))=true := by decide +kernel

theorem checked (a b h : Nat) (ha : a<128) (hb : b<128) (hh : h<4)
    (aa : allowedShape a=true) (bb : allowedShape b=true)
    (enough : enoughShape a b h=true) : verified a b h=true := by
  have source : a∈shapes := List.mem_filter.mpr ⟨List.mem_range.mpr ha,aa⟩
  have target : b∈shapes := List.mem_filter.mpr ⟨List.mem_range.mpr hb,bb⟩
  have known := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp audit a source) b target)
    h (List.mem_range.mpr hh)
  simpa [enough] using known

#print axioms checked
end Erdos556External.Odd35TriangleSixSecondTable11
