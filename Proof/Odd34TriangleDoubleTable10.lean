module
import all Odd34TriangleCertificates10

namespace Erdos556External.Odd34TriangleDoubleTable10
open Odd34TriangleCertificates10
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def path (q i j : Nat) : Bool := decide (i<q+1 ∧ j<q+1 ∧ (i+1=j ∨ j+1=i))

def oneFan (q a endpoint i j : Nat) : Bool :=
  (decide (i=endpoint ∧ j<q+1) && Nat.testBit a j) ||
    (decide (j=endpoint ∧ i<q+1) && Nat.testBit a i)

def base (q a b : Nat) {n : Nat} (i j : Fin n) : Bool :=
  path q i.val j.val || oneFan q a (q+1) i.val j.val || oneFan q b (q+2) i.val j.val

def shapeList (q a : Nat) := (List.range (q+1)).filter (Nat.testBit a)

def allowedShape (q a : Nat) : Bool :=
  decide (2≤(shapeList q a).length) &&
    (List.range q).all (fun i=>!(Nat.testBit a i && Nat.testBit a (i+1)))

def enoughShape (q a b h : Nat) : Bool :=
  decide (5≤(shapeList q a).length+(shapeList q b).length) &&
    decide (2≤((List.range 4).filter (fun i=>Nat.testBit a (h+i) && Nat.testBit b (h+i))).length)

def row {q : Nat} (h : Fin (q-2)) (r : Fin 4) : Fin (q+1+3) :=
  [⟨q+1,by omega⟩,⟨q+2,by omega⟩,⟨h.val+1,by omega⟩,⟨h.val+2,by omega⟩][r.val]

def extraLabel (q : Nat) : Fin (q+1+3) := ⟨q+3,by omega⟩

def cost (q a b : Nat) (source : Fin (q+1)) : Nat :=
  (q+2)/2+(shapeList q a).length+(shapeList q b).length+
    (if a.testBit source.val then 1 else 0)+(if b.testBit source.val then 1 else 0)

inductive Result (q : Nat) where
  | impossible (cert : Certificate q (q+1+2))
  | transfer (source : Fin (q+1)) (close : Fin 4→Certificate q (q+1+3))

set_option maxHeartbeats 0 in
def data : (q : Nat)→Nat→Nat→Nat→Result q
  | 5,5,21,0 => .transfer 3 (fun r=>[.detour2 (fun i=>[0,1,2,6,8,3,4,5][i.val]),.detour2 (fun i=>[0,1,2,3,8,7,4,5][i.val]),.detour2 (fun i=>[0,1,8,3,2,7,4,5][i.val]),.triangle 3 2 8][r.val])
  | 5,5,37,0 => .transfer 3 (fun r=>[.detour2 (fun i=>[0,1,2,6,8,3,4,5][i.val]),.detour1 (fun i=>[0,1,2,3,8,7,5][i.val]),.detour1 (fun i=>[0,1,8,3,2,7,5][i.val]),.triangle 3 2 8][r.val])
  | 5,9,41,0 => .transfer 4 (fun r=>[.detour2 (fun i=>[0,1,2,3,6,8,4,5][i.val]),.detour2 (fun i=>[0,1,2,3,4,8,7,5][i.val]),.detour1 (fun i=>[0,1,8,4,3,7,5][i.val]),.detour2 (fun i=>[0,1,2,8,4,3,7,5][i.val])][r.val])
  | 5,10,42,0 => .transfer 0 (fun r=>[.detour2 (fun i=>[0,8,6,1,2,3,4,5][i.val]),.detour2 (fun i=>[0,8,7,1,2,3,4,5][i.val]),.triangle 0 1 8,.detour2 (fun i=>[0,8,2,1,6,3,4,5][i.val])][r.val])
  | 5,10,42,1 => .transfer 0 (fun r=>[.detour2 (fun i=>[0,8,6,1,2,3,4,5][i.val]),.detour2 (fun i=>[0,8,7,1,2,3,4,5][i.val]),.detour2 (fun i=>[0,8,2,1,6,3,4,5][i.val]),.detour1 (fun i=>[0,8,3,2,1,7,5][i.val])][r.val])
  | 5,20,21,1 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,8,6,2,3,4,5][i.val]),.detour2 (fun i=>[0,1,8,7,2,3,4,5][i.val]),.triangle 1 2 8,.detour2 (fun i=>[0,1,8,3,2,6,4,5][i.val])][r.val])
  | 5,20,21,2 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,8,6,2,3,4,5][i.val]),.detour2 (fun i=>[0,1,8,7,2,3,4,5][i.val]),.detour2 (fun i=>[0,1,8,3,2,6,4,5][i.val]),.detour1 (fun i=>[0,7,2,1,8,4,5][i.val])][r.val])
  | 5,36,37,2 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,8,6,2,3,4,5][i.val]),.detour2 (fun i=>[0,1,8,7,2,3,4,5][i.val]),.detour1 (fun i=>[0,1,8,3,2,6,5][i.val]),.detour2 (fun i=>[0,1,8,4,3,2,6,5][i.val])][r.val])
  | 5,40,41,2 => .transfer 2 (fun r=>[.detour2 (fun i=>[0,1,2,8,6,3,4,5][i.val]),.detour2 (fun i=>[0,1,2,8,7,3,4,5][i.val]),.triangle 2 3 8,.detour2 (fun i=>[0,1,2,8,4,3,6,5][i.val])][r.val])
  | 5,40,42,2 => .transfer 0 (fun r=>[.detour2 (fun i=>[0,8,6,3,2,1,7,5][i.val]),.detour2 (fun i=>[0,8,7,1,2,3,4,5][i.val]),.detour1 (fun i=>[0,8,3,2,1,7,5][i.val]),.detour2 (fun i=>[0,8,4,3,2,1,7,5][i.val])][r.val])
  | 5,21,5,0 => .transfer 3 (fun r=>[.detour2 (fun i=>[0,1,2,3,8,6,4,5][i.val]),.detour2 (fun i=>[0,1,2,7,8,3,4,5][i.val]),.detour2 (fun i=>[0,1,8,3,2,6,4,5][i.val]),.triangle 3 2 8][r.val])
  | 5,21,20,1 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,8,6,2,3,4,5][i.val]),.detour2 (fun i=>[0,1,8,7,2,3,4,5][i.val]),.triangle 1 2 8,.detour2 (fun i=>[0,1,8,3,2,6,4,5][i.val])][r.val])
  | 5,21,20,2 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,8,6,2,3,4,5][i.val]),.detour2 (fun i=>[0,1,8,7,2,3,4,5][i.val]),.detour2 (fun i=>[0,1,8,3,2,6,4,5][i.val]),.detour1 (fun i=>[0,6,2,1,8,4,5][i.val])][r.val])
  | 5,21,21,0 => .transfer 3 (fun r=>[.detour2 (fun i=>[0,1,2,3,8,6,4,5][i.val]),.detour2 (fun i=>[0,1,2,3,8,7,4,5][i.val]),.detour2 (fun i=>[0,1,8,3,2,6,4,5][i.val]),.triangle 3 2 8][r.val])
  | 5,21,21,1 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,8,6,2,3,4,5][i.val]),.detour2 (fun i=>[0,1,8,7,2,3,4,5][i.val]),.triangle 1 2 8,.detour2 (fun i=>[0,1,8,3,2,6,4,5][i.val])][r.val])
  | 5,21,21,2 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,8,6,2,3,4,5][i.val]),.detour2 (fun i=>[0,1,8,7,2,3,4,5][i.val]),.detour2 (fun i=>[0,1,8,3,2,6,4,5][i.val]),.detour1 (fun i=>[0,6,2,1,8,4,5][i.val])][r.val])
  | 5,21,37,0 => .impossible (.detour1 (fun i=>[0,6,4,3,2,7,5][i.val]))
  | 5,37,5,0 => .transfer 3 (fun r=>[.detour1 (fun i=>[0,1,2,3,8,6,5][i.val]),.detour2 (fun i=>[0,1,2,7,8,3,4,5][i.val]),.detour1 (fun i=>[0,1,8,3,2,6,5][i.val]),.triangle 3 2 8][r.val])
  | 5,37,36,2 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,8,6,2,3,4,5][i.val]),.detour2 (fun i=>[0,1,8,7,2,3,4,5][i.val]),.detour1 (fun i=>[0,1,8,3,2,6,5][i.val]),.detour2 (fun i=>[0,1,8,4,3,2,6,5][i.val])][r.val])
  | 5,37,21,0 => .impossible (.detour1 (fun i=>[0,7,4,3,2,6,5][i.val]))
  | 5,37,37,0 => .transfer 3 (fun r=>[.detour1 (fun i=>[0,1,2,3,8,6,5][i.val]),.detour1 (fun i=>[0,1,2,3,8,7,5][i.val]),.detour1 (fun i=>[0,1,8,3,2,6,5][i.val]),.triangle 3 2 8][r.val])
  | 5,37,37,2 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,8,6,2,3,4,5][i.val]),.detour2 (fun i=>[0,1,8,7,2,3,4,5][i.val]),.detour1 (fun i=>[0,1,8,3,2,6,5][i.val]),.detour2 (fun i=>[0,1,8,4,3,2,6,5][i.val])][r.val])
  | 5,41,9,0 => .transfer 4 (fun r=>[.detour2 (fun i=>[0,1,2,3,4,8,6,5][i.val]),.detour2 (fun i=>[0,1,2,3,7,8,4,5][i.val]),.detour1 (fun i=>[0,1,8,4,3,6,5][i.val]),.detour2 (fun i=>[0,1,2,8,4,3,6,5][i.val])][r.val])
  | 5,41,40,2 => .transfer 2 (fun r=>[.detour2 (fun i=>[0,1,2,8,6,3,4,5][i.val]),.detour2 (fun i=>[0,1,2,8,7,3,4,5][i.val]),.triangle 2 3 8,.detour2 (fun i=>[0,1,2,8,4,3,6,5][i.val])][r.val])
  | 5,41,41,0 => .transfer 4 (fun r=>[.detour2 (fun i=>[0,1,2,3,4,8,6,5][i.val]),.detour2 (fun i=>[0,1,2,3,4,8,7,5][i.val]),.detour1 (fun i=>[0,1,8,4,3,6,5][i.val]),.detour2 (fun i=>[0,1,2,8,4,3,6,5][i.val])][r.val])
  | 5,41,41,2 => .transfer 2 (fun r=>[.detour2 (fun i=>[0,1,2,8,6,3,4,5][i.val]),.detour2 (fun i=>[0,1,2,8,7,3,4,5][i.val]),.triangle 2 3 8,.detour2 (fun i=>[0,1,2,8,4,3,6,5][i.val])][r.val])
  | 5,41,42,2 => .impossible (.detour1 (fun i=>[0,6,3,2,1,7,5][i.val]))
  | 5,42,10,0 => .transfer 0 (fun r=>[.detour2 (fun i=>[0,8,6,1,2,3,4,5][i.val]),.detour2 (fun i=>[0,8,7,1,2,3,4,5][i.val]),.triangle 0 1 8,.detour2 (fun i=>[0,8,2,1,6,3,4,5][i.val])][r.val])
  | 5,42,10,1 => .transfer 0 (fun r=>[.detour2 (fun i=>[0,8,6,1,2,3,4,5][i.val]),.detour2 (fun i=>[0,8,7,1,2,3,4,5][i.val]),.detour2 (fun i=>[0,8,2,1,6,3,4,5][i.val]),.detour1 (fun i=>[0,8,3,2,1,6,5][i.val])][r.val])
  | 5,42,40,2 => .transfer 0 (fun r=>[.detour2 (fun i=>[0,8,6,1,2,3,4,5][i.val]),.detour2 (fun i=>[0,8,7,3,2,1,6,5][i.val]),.detour1 (fun i=>[0,8,3,2,1,6,5][i.val]),.detour2 (fun i=>[0,8,4,3,2,1,6,5][i.val])][r.val])
  | 5,42,41,2 => .impossible (.detour1 (fun i=>[0,7,3,2,1,6,5][i.val]))
  | 5,42,42,0 => .transfer 0 (fun r=>[.detour2 (fun i=>[0,8,6,1,2,3,4,5][i.val]),.detour2 (fun i=>[0,8,7,1,2,3,4,5][i.val]),.triangle 0 1 8,.detour2 (fun i=>[0,8,2,1,6,3,4,5][i.val])][r.val])
  | 5,42,42,1 => .transfer 0 (fun r=>[.detour2 (fun i=>[0,8,6,1,2,3,4,5][i.val]),.detour2 (fun i=>[0,8,7,1,2,3,4,5][i.val]),.detour2 (fun i=>[0,8,2,1,6,3,4,5][i.val]),.detour1 (fun i=>[0,8,3,2,1,6,5][i.val])][r.val])
  | 5,42,42,2 => .transfer 0 (fun r=>[.detour2 (fun i=>[0,8,6,1,2,3,4,5][i.val]),.detour2 (fun i=>[0,8,7,1,2,3,4,5][i.val]),.detour1 (fun i=>[0,8,3,2,1,6,5][i.val]),.detour2 (fun i=>[0,8,4,3,2,1,6,5][i.val])][r.val])
  | 6,5,21,0 => .transfer 3 (fun r=>[.detour2 (fun i=>[0,1,2,7,9,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,3,9,8,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,3,2,8,4,5,6][i.val]),.triangle 3 2 9][r.val])
  | 6,5,37,0 => .transfer 3 (fun r=>[.detour2 (fun i=>[0,1,2,7,9,3,4,5,6][i.val]),.detour1 (fun i=>[0,1,2,3,9,8,5,6][i.val]),.detour1 (fun i=>[0,1,9,3,2,8,5,6][i.val]),.triangle 3 2 9][r.val])
  | 6,5,69,0 => .transfer 3 (fun r=>[.detour2 (fun i=>[0,1,2,7,9,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,8,9,3,4,5,6][i.val]),.detour2 (fun i=>[0,7,2,1,9,3,4,5,6][i.val]),.triangle 3 2 9][r.val])
  | 6,5,85,0 => .transfer 3 (fun r=>[.detour2 (fun i=>[0,1,2,7,9,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,3,9,8,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,3,2,8,4,5,6][i.val]),.triangle 3 2 9][r.val])
  | 6,9,41,0 => .transfer 4 (fun r=>[.detour2 (fun i=>[0,1,2,3,7,9,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,3,4,9,8,5,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,8,5,6][i.val]),.detour2 (fun i=>[0,1,2,9,4,3,8,5,6][i.val])][r.val])
  | 6,9,73,0 => .transfer 4 (fun r=>[.detour2 (fun i=>[0,1,2,3,7,9,4,5,6][i.val]),.detour1 (fun i=>[0,1,2,3,4,9,8,6][i.val]),.detour2 (fun i=>[0,7,3,2,1,9,4,5,6][i.val]),.detour1 (fun i=>[0,1,2,9,4,3,8,6][i.val])][r.val])
  | 6,10,42,0 => .transfer 0 (fun r=>[.detour2 (fun i=>[0,9,7,1,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,9,8,1,2,3,4,5,6][i.val]),.triangle 0 1 9,.detour2 (fun i=>[0,9,2,1,7,3,4,5,6][i.val])][r.val])
  | 6,10,42,1 => .transfer 0 (fun r=>[.detour2 (fun i=>[0,9,7,1,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,9,8,1,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,9,2,1,7,3,4,5,6][i.val]),.detour1 (fun i=>[0,9,3,2,1,8,5,6][i.val])][r.val])
  | 6,10,74,0 => .transfer 0 (fun r=>[.detour2 (fun i=>[0,9,7,1,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,9,8,1,2,3,4,5,6][i.val]),.triangle 0 1 9,.detour2 (fun i=>[0,9,2,1,7,3,4,5,6][i.val])][r.val])
  | 6,10,74,1 => .transfer 4 (fun r=>[.detour2 (fun i=>[0,1,2,3,7,9,4,5,6][i.val]),.detour1 (fun i=>[0,1,2,3,4,9,8,6][i.val]),.detour1 (fun i=>[0,1,2,9,4,3,8,6][i.val]),.triangle 4 3 9][r.val])
  | 6,18,82,1 => .transfer 0 (fun r=>[.detour2 (fun i=>[0,9,7,1,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,9,8,1,2,3,4,5,6][i.val]),.detour1 (fun i=>[0,9,2,1,7,4,5,6][i.val]),.detour2 (fun i=>[0,9,3,2,1,7,4,5,6][i.val])][r.val])
  | 6,20,21,1 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.triangle 1 2 9,.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val])][r.val])
  | 6,20,21,2 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val]),.detour1 (fun i=>[0,8,2,1,9,4,5,6][i.val])][r.val])
  | 6,20,84,1 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.triangle 1 2 9,.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val])][r.val])
  | 6,20,84,2 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,2,8,6][i.val])][r.val])
  | 6,20,85,1 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.triangle 1 2 9,.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val])][r.val])
  | 6,20,85,2 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,2,8,6][i.val])][r.val])
  | 6,36,37,2 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,3,2,7,5,6][i.val]),.detour2 (fun i=>[0,1,9,4,3,2,7,5,6][i.val])][r.val])
  | 6,40,41,2 => .transfer 2 (fun r=>[.detour2 (fun i=>[0,1,2,9,7,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,9,8,3,4,5,6][i.val]),.triangle 2 3 9,.detour2 (fun i=>[0,1,2,9,4,3,7,5,6][i.val])][r.val])
  | 6,40,41,3 => .transfer 1 (fun r=>[.detour1 (fun i=>[0,1,9,7,3,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,8,3,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,7,5,6][i.val]),.detour1 (fun i=>[0,8,3,2,1,9,5,6][i.val])][r.val])
  | 6,40,42,2 => .transfer 0 (fun r=>[.detour2 (fun i=>[0,9,7,3,2,1,8,5,6][i.val]),.detour2 (fun i=>[0,9,8,1,2,3,4,5,6][i.val]),.detour1 (fun i=>[0,9,3,2,1,8,5,6][i.val]),.detour2 (fun i=>[0,9,4,3,2,1,8,5,6][i.val])][r.val])
  | 6,40,42,3 => .transfer 2 (fun r=>[.detour2 (fun i=>[0,1,2,9,7,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,9,8,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,9,4,3,7,5,6][i.val]),.detour1 (fun i=>[0,1,8,3,2,9,5,6][i.val])][r.val])
  | 6,72,73,3 => .transfer 1 (fun r=>[.detour1 (fun i=>[0,1,9,7,3,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,8,3,4,5,6][i.val]),.detour2 (fun i=>[0,8,3,2,1,9,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,5,4,3,7,6][i.val])][r.val])
  | 6,72,74,3 => .transfer 0 (fun r=>[.detour1 (fun i=>[0,9,7,3,2,1,8,6][i.val]),.detour2 (fun i=>[0,9,8,1,2,3,4,5,6][i.val]),.detour1 (fun i=>[0,9,4,3,2,1,8,6][i.val]),.detour2 (fun i=>[0,9,5,4,3,2,1,8,6][i.val])][r.val])
  | 6,80,81,3 => .transfer 3 (fun r=>[.detour2 (fun i=>[0,1,2,3,9,7,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,3,9,8,4,5,6][i.val]),.triangle 3 4 9,.detour2 (fun i=>[0,1,2,3,9,5,4,7,6][i.val])][r.val])
  | 6,80,82,3 => .transfer 0 (fun r=>[.detour2 (fun i=>[0,9,7,4,3,2,1,8,6][i.val]),.detour2 (fun i=>[0,9,8,1,2,3,4,5,6][i.val]),.detour1 (fun i=>[0,9,4,3,2,1,8,6][i.val]),.detour2 (fun i=>[0,9,5,4,3,2,1,8,6][i.val])][r.val])
  | 6,80,84,3 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,4,3,2,8,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,2,8,6][i.val]),.detour2 (fun i=>[0,1,9,5,4,3,2,8,6][i.val])][r.val])
  | 6,80,85,3 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,4,3,2,8,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,2,8,6][i.val]),.detour2 (fun i=>[0,1,9,5,4,3,2,8,6][i.val])][r.val])
  | 6,21,5,0 => .transfer 3 (fun r=>[.detour2 (fun i=>[0,1,2,3,9,7,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,8,9,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val]),.triangle 3 2 9][r.val])
  | 6,21,20,1 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.triangle 1 2 9,.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val])][r.val])
  | 6,21,20,2 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val]),.detour1 (fun i=>[0,7,2,1,9,4,5,6][i.val])][r.val])
  | 6,21,21,0 => .transfer 3 (fun r=>[.detour2 (fun i=>[0,1,2,3,9,7,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,3,9,8,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val]),.triangle 3 2 9][r.val])
  | 6,21,21,1 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.triangle 1 2 9,.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val])][r.val])
  | 6,21,21,2 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val]),.detour1 (fun i=>[0,7,2,1,9,4,5,6][i.val])][r.val])
  | 6,21,37,0 => .impossible (.detour1 (fun i=>[0,7,4,3,2,8,5,6][i.val]))
  | 6,21,69,0 => .transfer 3 (fun r=>[.detour2 (fun i=>[0,1,2,3,9,7,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,7,4,3,9,8,6][i.val]),.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val]),.triangle 3 2 9][r.val])
  | 6,21,84,1 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.triangle 1 2 9,.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val])][r.val])
  | 6,21,84,2 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,2,8,6][i.val])][r.val])
  | 6,21,85,0 => .transfer 3 (fun r=>[.detour2 (fun i=>[0,1,2,3,9,7,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,3,9,8,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val]),.triangle 3 2 9][r.val])
  | 6,21,85,1 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.triangle 1 2 9,.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val])][r.val])
  | 6,21,85,2 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,2,8,6][i.val])][r.val])
  | 6,37,5,0 => .transfer 3 (fun r=>[.detour1 (fun i=>[0,1,2,3,9,7,5,6][i.val]),.detour2 (fun i=>[0,1,2,8,9,3,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,3,2,7,5,6][i.val]),.triangle 3 2 9][r.val])
  | 6,37,36,2 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,3,2,7,5,6][i.val]),.detour2 (fun i=>[0,1,9,4,3,2,7,5,6][i.val])][r.val])
  | 6,37,21,0 => .impossible (.detour1 (fun i=>[0,8,4,3,2,7,5,6][i.val]))
  | 6,37,37,0 => .transfer 3 (fun r=>[.detour1 (fun i=>[0,1,2,3,9,7,5,6][i.val]),.detour1 (fun i=>[0,1,2,3,9,8,5,6][i.val]),.detour1 (fun i=>[0,1,9,3,2,7,5,6][i.val]),.triangle 3 2 9][r.val])
  | 6,37,37,2 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,3,2,7,5,6][i.val]),.detour2 (fun i=>[0,1,9,4,3,2,7,5,6][i.val])][r.val])
  | 6,37,69,0 => .impossible (.detour1 (fun i=>[0,7,5,4,3,2,8,6][i.val]))
  | 6,37,85,0 => .impossible (.detour1 (fun i=>[0,1,2,7,5,4,8,6][i.val]))
  | 6,69,5,0 => .transfer 3 (fun r=>[.detour2 (fun i=>[0,1,2,7,9,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,8,9,3,4,5,6][i.val]),.detour2 (fun i=>[0,7,2,1,9,3,4,5,6][i.val]),.triangle 3 2 9][r.val])
  | 6,69,21,0 => .transfer 3 (fun r=>[.detour2 (fun i=>[0,1,2,7,9,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,3,9,8,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,3,2,8,4,5,6][i.val]),.triangle 3 2 9][r.val])
  | 6,69,37,0 => .impossible (.detour1 (fun i=>[0,8,5,4,3,2,7,6][i.val]))
  | 6,69,69,0 => .transfer 3 (fun r=>[.detour2 (fun i=>[0,1,2,7,9,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,8,9,3,4,5,6][i.val]),.detour2 (fun i=>[0,7,2,1,9,3,4,5,6][i.val]),.triangle 3 2 9][r.val])
  | 6,69,85,0 => .transfer 3 (fun r=>[.detour2 (fun i=>[0,1,2,7,9,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,3,9,8,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,3,2,8,4,5,6][i.val]),.triangle 3 2 9][r.val])
  | 6,41,9,0 => .transfer 4 (fun r=>[.detour2 (fun i=>[0,1,2,3,4,9,7,5,6][i.val]),.detour2 (fun i=>[0,1,2,3,8,9,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,7,5,6][i.val]),.detour2 (fun i=>[0,1,2,9,4,3,7,5,6][i.val])][r.val])
  | 6,41,40,2 => .transfer 2 (fun r=>[.detour2 (fun i=>[0,1,2,9,7,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,9,8,3,4,5,6][i.val]),.triangle 2 3 9,.detour2 (fun i=>[0,1,2,9,4,3,7,5,6][i.val])][r.val])
  | 6,41,40,3 => .transfer 1 (fun r=>[.detour1 (fun i=>[0,1,9,7,3,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,8,3,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,7,5,6][i.val]),.detour1 (fun i=>[0,7,3,2,1,9,5,6][i.val])][r.val])
  | 6,41,41,0 => .transfer 4 (fun r=>[.detour2 (fun i=>[0,1,2,3,4,9,7,5,6][i.val]),.detour2 (fun i=>[0,1,2,3,4,9,8,5,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,7,5,6][i.val]),.detour2 (fun i=>[0,1,2,9,4,3,7,5,6][i.val])][r.val])
  | 6,41,41,2 => .transfer 2 (fun r=>[.detour2 (fun i=>[0,1,2,9,7,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,9,8,3,4,5,6][i.val]),.triangle 2 3 9,.detour2 (fun i=>[0,1,2,9,4,3,7,5,6][i.val])][r.val])
  | 6,41,41,3 => .transfer 1 (fun r=>[.detour1 (fun i=>[0,1,9,7,3,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,8,3,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,7,5,6][i.val]),.detour1 (fun i=>[0,7,3,2,1,9,5,6][i.val])][r.val])
  | 6,41,73,0 => .transfer 4 (fun r=>[.detour2 (fun i=>[0,1,2,3,4,9,7,5,6][i.val]),.detour1 (fun i=>[0,1,2,3,4,9,8,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,7,5,6][i.val]),.detour2 (fun i=>[0,1,2,9,4,3,7,5,6][i.val])][r.val])
  | 6,41,42,2 => .impossible (.detour1 (fun i=>[0,7,3,2,1,8,5,6][i.val]))
  | 6,41,42,3 => .impossible (.detour1 (fun i=>[0,7,3,2,1,8,5,6][i.val]))
  | 6,73,9,0 => .transfer 4 (fun r=>[.detour1 (fun i=>[0,1,2,3,4,9,7,6][i.val]),.detour2 (fun i=>[0,1,2,3,8,9,4,5,6][i.val]),.detour2 (fun i=>[0,7,3,2,1,9,4,5,6][i.val]),.detour1 (fun i=>[0,1,2,9,4,3,7,6][i.val])][r.val])
  | 6,73,72,3 => .transfer 1 (fun r=>[.detour1 (fun i=>[0,1,9,7,3,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,8,3,4,5,6][i.val]),.detour2 (fun i=>[0,7,3,2,1,9,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,5,4,3,7,6][i.val])][r.val])
  | 6,73,41,0 => .transfer 4 (fun r=>[.detour1 (fun i=>[0,1,2,3,4,9,7,6][i.val]),.detour2 (fun i=>[0,1,2,3,4,9,8,5,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,8,5,6][i.val]),.detour1 (fun i=>[0,1,2,9,4,3,7,6][i.val])][r.val])
  | 6,73,73,0 => .transfer 4 (fun r=>[.detour1 (fun i=>[0,1,2,3,4,9,7,6][i.val]),.detour1 (fun i=>[0,1,2,3,4,9,8,6][i.val]),.detour2 (fun i=>[0,7,3,2,1,9,4,5,6][i.val]),.detour1 (fun i=>[0,1,2,9,4,3,7,6][i.val])][r.val])
  | 6,73,73,3 => .transfer 1 (fun r=>[.detour1 (fun i=>[0,1,9,7,3,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,8,3,4,5,6][i.val]),.detour2 (fun i=>[0,7,3,2,1,9,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,5,4,3,7,6][i.val])][r.val])
  | 6,73,74,3 => .transfer 0 (fun r=>[.triangle 0 7 9,.detour2 (fun i=>[0,9,8,1,2,3,4,5,6][i.val]),.detour1 (fun i=>[0,9,4,3,2,1,8,6][i.val]),.detour2 (fun i=>[0,9,5,4,3,2,1,8,6][i.val])][r.val])
  | 6,81,80,3 => .transfer 3 (fun r=>[.detour2 (fun i=>[0,1,2,3,9,7,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,3,9,8,4,5,6][i.val]),.triangle 3 4 9,.detour2 (fun i=>[0,1,2,3,9,5,4,7,6][i.val])][r.val])
  | 6,81,81,3 => .transfer 3 (fun r=>[.detour2 (fun i=>[0,1,2,3,9,7,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,3,9,8,4,5,6][i.val]),.triangle 3 4 9,.detour2 (fun i=>[0,1,2,3,9,5,4,7,6][i.val])][r.val])
  | 6,81,82,3 => .impossible (.detour1 (fun i=>[0,7,4,3,2,1,8,6][i.val]))
  | 6,81,84,3 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,4,3,2,8,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,2,8,6][i.val]),.detour2 (fun i=>[0,1,9,5,4,3,2,8,6][i.val])][r.val])
  | 6,81,85,3 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,4,3,2,8,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,2,8,6][i.val]),.detour2 (fun i=>[0,1,9,5,4,3,2,8,6][i.val])][r.val])
  | 6,42,10,0 => .transfer 0 (fun r=>[.detour2 (fun i=>[0,9,7,1,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,9,8,1,2,3,4,5,6][i.val]),.triangle 0 1 9,.detour2 (fun i=>[0,9,2,1,7,3,4,5,6][i.val])][r.val])
  | 6,42,10,1 => .transfer 0 (fun r=>[.detour2 (fun i=>[0,9,7,1,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,9,8,1,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,9,2,1,7,3,4,5,6][i.val]),.detour1 (fun i=>[0,9,3,2,1,7,5,6][i.val])][r.val])
  | 6,42,40,2 => .transfer 0 (fun r=>[.detour2 (fun i=>[0,9,7,1,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,9,8,3,2,1,7,5,6][i.val]),.detour1 (fun i=>[0,9,3,2,1,7,5,6][i.val]),.detour2 (fun i=>[0,9,4,3,2,1,7,5,6][i.val])][r.val])
  | 6,42,40,3 => .transfer 2 (fun r=>[.detour2 (fun i=>[0,1,2,9,7,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,9,8,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,9,4,3,7,5,6][i.val]),.detour1 (fun i=>[0,1,7,3,2,9,5,6][i.val])][r.val])
  | 6,42,41,2 => .impossible (.detour1 (fun i=>[0,8,3,2,1,7,5,6][i.val]))
  | 6,42,41,3 => .impossible (.detour1 (fun i=>[0,8,3,2,1,7,5,6][i.val]))
  | 6,42,42,0 => .transfer 0 (fun r=>[.detour2 (fun i=>[0,9,7,1,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,9,8,1,2,3,4,5,6][i.val]),.triangle 0 1 9,.detour2 (fun i=>[0,9,2,1,7,3,4,5,6][i.val])][r.val])
  | 6,42,42,1 => .transfer 0 (fun r=>[.detour2 (fun i=>[0,9,7,1,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,9,8,1,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,9,2,1,7,3,4,5,6][i.val]),.detour1 (fun i=>[0,9,3,2,1,7,5,6][i.val])][r.val])
  | 6,42,42,2 => .transfer 0 (fun r=>[.detour2 (fun i=>[0,9,7,1,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,9,8,1,2,3,4,5,6][i.val]),.detour1 (fun i=>[0,9,3,2,1,7,5,6][i.val]),.detour2 (fun i=>[0,9,4,3,2,1,7,5,6][i.val])][r.val])
  | 6,42,42,3 => .transfer 2 (fun r=>[.detour2 (fun i=>[0,1,2,9,7,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,9,8,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,9,4,3,7,5,6][i.val]),.detour1 (fun i=>[0,1,7,3,2,9,5,6][i.val])][r.val])
  | 6,42,74,0 => .impossible (.detour1 (fun i=>[0,1,7,5,4,3,8,6][i.val]))
  | 6,42,74,1 => .impossible (.detour1 (fun i=>[0,1,7,5,4,3,8,6][i.val]))
  | 6,74,10,0 => .transfer 0 (fun r=>[.detour2 (fun i=>[0,9,7,1,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,9,8,1,2,3,4,5,6][i.val]),.triangle 0 1 9,.detour2 (fun i=>[0,9,2,1,7,3,4,5,6][i.val])][r.val])
  | 6,74,10,1 => .transfer 4 (fun r=>[.detour1 (fun i=>[0,1,2,3,4,9,7,6][i.val]),.detour2 (fun i=>[0,1,2,3,8,9,4,5,6][i.val]),.detour1 (fun i=>[0,1,2,9,4,3,7,6][i.val]),.triangle 4 3 9][r.val])
  | 6,74,72,3 => .transfer 0 (fun r=>[.detour2 (fun i=>[0,9,7,1,2,3,4,5,6][i.val]),.detour1 (fun i=>[0,9,8,3,2,1,7,6][i.val]),.detour1 (fun i=>[0,9,4,3,2,1,7,6][i.val]),.detour2 (fun i=>[0,9,5,4,3,2,1,7,6][i.val])][r.val])
  | 6,74,73,3 => .transfer 0 (fun r=>[.detour2 (fun i=>[0,9,7,1,2,3,4,5,6][i.val]),.triangle 0 8 9,.detour1 (fun i=>[0,9,4,3,2,1,7,6][i.val]),.detour2 (fun i=>[0,9,5,4,3,2,1,7,6][i.val])][r.val])
  | 6,74,42,0 => .impossible (.detour1 (fun i=>[0,1,8,5,4,3,7,6][i.val]))
  | 6,74,42,1 => .impossible (.detour1 (fun i=>[0,1,8,5,4,3,7,6][i.val]))
  | 6,74,74,0 => .transfer 0 (fun r=>[.detour2 (fun i=>[0,9,7,1,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,9,8,1,2,3,4,5,6][i.val]),.triangle 0 1 9,.detour2 (fun i=>[0,9,2,1,7,3,4,5,6][i.val])][r.val])
  | 6,74,74,1 => .transfer 4 (fun r=>[.detour1 (fun i=>[0,1,2,3,4,9,7,6][i.val]),.detour1 (fun i=>[0,1,2,3,4,9,8,6][i.val]),.detour1 (fun i=>[0,1,2,9,4,3,7,6][i.val]),.triangle 4 3 9][r.val])
  | 6,74,74,3 => .transfer 0 (fun r=>[.detour2 (fun i=>[0,9,7,1,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,9,8,1,2,3,4,5,6][i.val]),.detour1 (fun i=>[0,9,4,3,2,1,7,6][i.val]),.detour2 (fun i=>[0,9,5,4,3,2,1,7,6][i.val])][r.val])
  | 6,82,18,1 => .transfer 0 (fun r=>[.detour2 (fun i=>[0,9,7,1,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,9,8,1,2,3,4,5,6][i.val]),.detour1 (fun i=>[0,9,2,1,7,4,5,6][i.val]),.detour2 (fun i=>[0,9,3,2,1,7,4,5,6][i.val])][r.val])
  | 6,82,80,3 => .transfer 0 (fun r=>[.detour2 (fun i=>[0,9,7,1,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,9,8,4,3,2,1,7,6][i.val]),.detour1 (fun i=>[0,9,4,3,2,1,7,6][i.val]),.detour2 (fun i=>[0,9,5,4,3,2,1,7,6][i.val])][r.val])
  | 6,82,81,3 => .impossible (.detour1 (fun i=>[0,8,4,3,2,1,7,6][i.val]))
  | 6,82,82,1 => .transfer 0 (fun r=>[.detour2 (fun i=>[0,9,7,1,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,9,8,1,2,3,4,5,6][i.val]),.detour1 (fun i=>[0,9,2,1,7,4,5,6][i.val]),.detour2 (fun i=>[0,9,3,2,1,7,4,5,6][i.val])][r.val])
  | 6,82,82,3 => .transfer 0 (fun r=>[.detour2 (fun i=>[0,9,7,1,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,9,8,1,2,3,4,5,6][i.val]),.detour1 (fun i=>[0,9,4,3,2,1,7,6][i.val]),.detour2 (fun i=>[0,9,5,4,3,2,1,7,6][i.val])][r.val])
  | 6,82,84,3 => .impossible (.detour1 (fun i=>[0,1,7,4,3,2,8,6][i.val]))
  | 6,82,85,3 => .impossible (.detour1 (fun i=>[0,1,7,4,3,2,8,6][i.val]))
  | 6,84,20,1 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.triangle 1 2 9,.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val])][r.val])
  | 6,84,20,2 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,2,7,6][i.val])][r.val])
  | 6,84,80,3 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,4,3,2,7,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,2,7,6][i.val]),.detour2 (fun i=>[0,1,9,5,4,3,2,7,6][i.val])][r.val])
  | 6,84,21,1 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.triangle 1 2 9,.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val])][r.val])
  | 6,84,21,2 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,2,7,6][i.val])][r.val])
  | 6,84,81,3 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,4,3,2,7,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,2,7,6][i.val]),.detour2 (fun i=>[0,1,9,5,4,3,2,7,6][i.val])][r.val])
  | 6,84,82,3 => .impossible (.detour1 (fun i=>[0,1,8,4,3,2,7,6][i.val]))
  | 6,84,84,1 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.triangle 1 2 9,.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val])][r.val])
  | 6,84,84,2 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,2,7,6][i.val])][r.val])
  | 6,84,84,3 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,2,7,6][i.val]),.detour2 (fun i=>[0,1,9,5,4,3,2,7,6][i.val])][r.val])
  | 6,84,85,1 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.triangle 1 2 9,.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val])][r.val])
  | 6,84,85,2 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,2,7,6][i.val])][r.val])
  | 6,84,85,3 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,2,7,6][i.val]),.detour2 (fun i=>[0,1,9,5,4,3,2,7,6][i.val])][r.val])
  | 6,85,5,0 => .transfer 3 (fun r=>[.detour2 (fun i=>[0,1,2,3,9,7,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,8,9,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val]),.triangle 3 2 9][r.val])
  | 6,85,20,1 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.triangle 1 2 9,.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val])][r.val])
  | 6,85,20,2 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,2,7,6][i.val])][r.val])
  | 6,85,80,3 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,4,3,2,7,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,2,7,6][i.val]),.detour2 (fun i=>[0,1,9,5,4,3,2,7,6][i.val])][r.val])
  | 6,85,21,0 => .transfer 3 (fun r=>[.detour2 (fun i=>[0,1,2,3,9,7,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,3,9,8,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val]),.triangle 3 2 9][r.val])
  | 6,85,21,1 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.triangle 1 2 9,.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val])][r.val])
  | 6,85,21,2 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,2,7,6][i.val])][r.val])
  | 6,85,37,0 => .impossible (.detour1 (fun i=>[0,1,2,8,5,4,7,6][i.val]))
  | 6,85,69,0 => .transfer 3 (fun r=>[.detour2 (fun i=>[0,1,2,3,9,7,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,7,4,3,9,8,6][i.val]),.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val]),.triangle 3 2 9][r.val])
  | 6,85,81,3 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,4,3,2,7,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,2,7,6][i.val]),.detour2 (fun i=>[0,1,9,5,4,3,2,7,6][i.val])][r.val])
  | 6,85,82,3 => .impossible (.detour1 (fun i=>[0,1,8,4,3,2,7,6][i.val]))
  | 6,85,84,1 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.triangle 1 2 9,.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val])][r.val])
  | 6,85,84,2 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,2,7,6][i.val])][r.val])
  | 6,85,84,3 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,2,7,6][i.val]),.detour2 (fun i=>[0,1,9,5,4,3,2,7,6][i.val])][r.val])
  | 6,85,85,0 => .transfer 3 (fun r=>[.detour2 (fun i=>[0,1,2,3,9,7,4,5,6][i.val]),.detour2 (fun i=>[0,1,2,3,9,8,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val]),.triangle 3 2 9][r.val])
  | 6,85,85,1 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.triangle 1 2 9,.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val])][r.val])
  | 6,85,85,2 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,3,2,7,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,2,7,6][i.val])][r.val])
  | 6,85,85,3 => .transfer 1 (fun r=>[.detour2 (fun i=>[0,1,9,7,2,3,4,5,6][i.val]),.detour2 (fun i=>[0,1,9,8,2,3,4,5,6][i.val]),.detour1 (fun i=>[0,1,9,4,3,2,7,6][i.val]),.detour2 (fun i=>[0,1,9,5,4,3,2,7,6][i.val])][r.val])
  | _,_,_,_ => .impossible .failure

def verified (q a b : Nat) (h : Fin (q-2)) : Bool :=
  match data q a b h.val with
  | .impossible cert => check (n:=2) (base q a b) cert
  | .transfer source close =>
      decide (cost q a b source≤12) &&
        (List.finRange 4).all (fun r=>check (n:=3)
          (augment (augment (base q a b) (source.castAdd 3) (extraLabel q)) (row h r) (extraLabel q))
          (close r))

private def shapes (q : Nat) := (List.range (2^(q+1))).filter (allowedShape q)

private theorem audit5 :
    (shapes 5).all (fun a=>(shapes 5).all (fun b=>(List.finRange 3).all
      (fun h=>if enoughShape 5 a b h.val then verified 5 a b h else true)))=true := by decide +kernel

private theorem audit6 :
    (shapes 6).all (fun a=>(shapes 6).all (fun b=>(List.finRange 4).all
      (fun h=>if enoughShape 6 a b h.val then verified 6 a b h else true)))=true := by decide +kernel

theorem checked (q a b : Nat) (h : Fin (q-2)) (width : q=5 ∨ q=6)
    (ha : a<2^(q+1)) (hb : b<2^(q+1)) (aa : allowedShape q a=true) (bb : allowedShape q b=true)
    (enough : enoughShape q a b h.val=true) : verified q a b h=true := by
  have source : a∈shapes q := List.mem_filter.mpr ⟨List.mem_range.mpr ha,aa⟩
  have target : b∈shapes q := List.mem_filter.mpr ⟨List.mem_range.mpr hb,bb⟩
  have known :
      (shapes q).all (fun i=>(shapes q).all (fun j=>(List.finRange (q-2)).all
        (fun h=>if enoughShape q i j h.val then verified q i j h else true)))=true := by
    rcases width with rfl|rfl
    · exact audit5
    exact audit6
  have yes := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp known a source) b target)
    h (List.mem_finRange _)
  simpa [enough] using yes

#print axioms checked
end Erdos556External.Odd34TriangleDoubleTable10
