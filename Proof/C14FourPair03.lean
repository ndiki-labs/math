module
import all C32Q3BareKeep
namespace Erdos556External.C14FourPair03
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Odd35LocalRoute
open Odd29ContactRoutes 
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
universe u

def gap (x y : Nat) := x-y+(y-x)

def mask (r s : Fin 7) : Nat :=
  match r.val,s.val with
  | 0,0 => 2
  | 0,1 => 54
  | 0,2 => 28
  | 0,3 => 28
  | 0,4 => 56
  | 0,5 => 62
  | 0,6 => 62
  | 1,0 => 54
  | 1,1 => 2
  | 1,2 => 54
  | 1,3 => 28
  | 1,4 => 56
  | 1,5 => 124
  | 1,6 => 124
  | 2,0 => 28
  | 2,1 => 54
  | 2,2 => 2
  | 2,3 => 54
  | 2,4 => 108
  | 2,5 => 124
  | 2,6 => 124
  | 3,0 => 28
  | 3,1 => 28
  | 3,2 => 54
  | 3,3 => 2
  | 3,4 => 6
  | 3,5 => 62
  | 3,6 => 62
  | 4,0 => 56
  | 4,1 => 56
  | 4,2 => 108
  | 4,3 => 6
  | 4,4 => 2
  | 4,5 => 124
  | 4,6 => 124
  | 5,0 => 62
  | 5,1 => 124
  | 5,2 => 124
  | 5,3 => 62
  | 5,4 => 124
  | 5,5 => 2
  | 5,6 => 108
  | 6,0 => 62
  | 6,1 => 124
  | 6,2 => 124
  | 6,3 => 62
  | 6,4 => 124
  | 6,5 => 108
  | 6,6 => 2
  | _,_ => 0
def conflict (r s : Fin 7) (d : Nat) := (mask r s).testBit d

def edges : Edges 7 := [(0, 1), (0, 5), (0, 6), (1, 2), (2, 3), (3, 4), (3, 5), (3, 6)]
def walk (r s : Fin 7) (d : Nat) : List (Fin 7) :=
  match r.val,s.val,d with
  | 0,0,1 => [0]
  | 0,1,1 => [0, 1]
  | 0,1,2 => [0, 1]
  | 0,1,4 => [0, 5, 3, 2, 1]
  | 0,1,5 => [0, 5, 3, 2, 1]
  | 0,2,2 => [0, 1, 2]
  | 0,2,3 => [0, 1, 2]
  | 0,2,4 => [0, 5, 3, 2]
  | 0,3,2 => [0, 5, 3]
  | 0,3,3 => [0, 1, 2, 3]
  | 0,3,4 => [0, 1, 2, 3]
  | 0,4,3 => [0, 5, 3, 4]
  | 0,4,4 => [0, 1, 2, 3, 4]
  | 0,4,5 => [0, 1, 2, 3, 4]
  | 0,5,1 => [0, 5]
  | 0,5,2 => [0, 5]
  | 0,5,3 => [0, 6, 3, 5]
  | 0,5,4 => [0, 1, 2, 3, 5]
  | 0,5,5 => [0, 1, 2, 3, 5]
  | 0,6,1 => [0, 6]
  | 0,6,2 => [0, 6]
  | 0,6,3 => [0, 5, 3, 6]
  | 0,6,4 => [0, 1, 2, 3, 6]
  | 0,6,5 => [0, 1, 2, 3, 6]
  | 1,0,1 => [1, 0]
  | 1,0,2 => [1, 0]
  | 1,0,4 => [1, 2, 3, 5, 0]
  | 1,0,5 => [1, 2, 3, 5, 0]
  | 1,1,1 => [1]
  | 1,2,1 => [1, 2]
  | 1,2,2 => [1, 2]
  | 1,2,4 => [1, 0, 5, 3, 2]
  | 1,2,5 => [1, 0, 5, 3, 2]
  | 1,3,2 => [1, 2, 3]
  | 1,3,3 => [1, 0, 5, 3]
  | 1,3,4 => [1, 0, 5, 3]
  | 1,4,3 => [1, 2, 3, 4]
  | 1,4,4 => [1, 0, 5, 3, 4]
  | 1,4,5 => [1, 0, 5, 3, 4]
  | 1,5,2 => [1, 0, 5]
  | 1,5,3 => [1, 0, 5]
  | 1,5,4 => [1, 0, 6, 3, 5]
  | 1,5,5 => [1, 0, 6, 3, 5]
  | 1,5,6 => [1, 2, 3, 6, 0, 5]
  | 1,6,2 => [1, 0, 6]
  | 1,6,3 => [1, 0, 6]
  | 1,6,4 => [1, 0, 5, 3, 6]
  | 1,6,5 => [1, 0, 5, 3, 6]
  | 1,6,6 => [1, 2, 3, 5, 0, 6]
  | 2,0,2 => [2, 1, 0]
  | 2,0,3 => [2, 1, 0]
  | 2,0,4 => [2, 3, 5, 0]
  | 2,1,1 => [2, 1]
  | 2,1,2 => [2, 1]
  | 2,1,4 => [2, 3, 5, 0, 1]
  | 2,1,5 => [2, 3, 5, 0, 1]
  | 2,2,1 => [2]
  | 2,3,1 => [2, 3]
  | 2,3,2 => [2, 3]
  | 2,3,4 => [2, 1, 0, 5, 3]
  | 2,3,5 => [2, 1, 0, 5, 3]
  | 2,4,2 => [2, 3, 4]
  | 2,4,3 => [2, 3, 4]
  | 2,4,5 => [2, 1, 0, 5, 3, 4]
  | 2,4,6 => [2, 1, 0, 5, 3, 4]
  | 2,5,2 => [2, 3, 5]
  | 2,5,3 => [2, 1, 0, 5]
  | 2,5,4 => [2, 1, 0, 5]
  | 2,5,5 => [2, 1, 0, 6, 3, 5]
  | 2,5,6 => [2, 1, 0, 6, 3, 5]
  | 2,6,2 => [2, 3, 6]
  | 2,6,3 => [2, 1, 0, 6]
  | 2,6,4 => [2, 1, 0, 6]
  | 2,6,5 => [2, 1, 0, 5, 3, 6]
  | 2,6,6 => [2, 1, 0, 5, 3, 6]
  | 3,0,2 => [3, 5, 0]
  | 3,0,3 => [3, 2, 1, 0]
  | 3,0,4 => [3, 2, 1, 0]
  | 3,1,2 => [3, 2, 1]
  | 3,1,3 => [3, 2, 1]
  | 3,1,4 => [3, 5, 0, 1]
  | 3,2,1 => [3, 2]
  | 3,2,2 => [3, 2]
  | 3,2,4 => [3, 5, 0, 1, 2]
  | 3,2,5 => [3, 5, 0, 1, 2]
  | 3,3,1 => [3]
  | 3,4,1 => [3, 4]
  | 3,4,2 => [3, 4]
  | 3,5,1 => [3, 5]
  | 3,5,2 => [3, 5]
  | 3,5,3 => [3, 6, 0, 5]
  | 3,5,4 => [3, 2, 1, 0, 5]
  | 3,5,5 => [3, 2, 1, 0, 5]
  | 3,6,1 => [3, 6]
  | 3,6,2 => [3, 6]
  | 3,6,3 => [3, 5, 0, 6]
  | 3,6,4 => [3, 2, 1, 0, 6]
  | 3,6,5 => [3, 2, 1, 0, 6]
  | 4,0,3 => [4, 3, 5, 0]
  | 4,0,4 => [4, 3, 2, 1, 0]
  | 4,0,5 => [4, 3, 2, 1, 0]
  | 4,1,3 => [4, 3, 2, 1]
  | 4,1,4 => [4, 3, 2, 1]
  | 4,1,5 => [4, 3, 5, 0, 1]
  | 4,2,2 => [4, 3, 2]
  | 4,2,3 => [4, 3, 2]
  | 4,2,5 => [4, 3, 5, 0, 1, 2]
  | 4,2,6 => [4, 3, 5, 0, 1, 2]
  | 4,3,1 => [4, 3]
  | 4,3,2 => [4, 3]
  | 4,4,1 => [4]
  | 4,5,2 => [4, 3, 5]
  | 4,5,3 => [4, 3, 5]
  | 4,5,4 => [4, 3, 6, 0, 5]
  | 4,5,5 => [4, 3, 2, 1, 0, 5]
  | 4,5,6 => [4, 3, 2, 1, 0, 5]
  | 4,6,2 => [4, 3, 6]
  | 4,6,3 => [4, 3, 6]
  | 4,6,4 => [4, 3, 5, 0, 6]
  | 4,6,5 => [4, 3, 2, 1, 0, 6]
  | 4,6,6 => [4, 3, 2, 1, 0, 6]
  | 5,0,1 => [5, 0]
  | 5,0,2 => [5, 0]
  | 5,0,3 => [5, 3, 6, 0]
  | 5,0,4 => [5, 3, 2, 1, 0]
  | 5,0,5 => [5, 3, 2, 1, 0]
  | 5,1,2 => [5, 0, 1]
  | 5,1,3 => [5, 0, 1]
  | 5,1,4 => [5, 3, 2, 1]
  | 5,1,5 => [5, 0, 6, 3, 2, 1]
  | 5,1,6 => [5, 0, 6, 3, 2, 1]
  | 5,2,2 => [5, 3, 2]
  | 5,2,3 => [5, 0, 1, 2]
  | 5,2,4 => [5, 0, 1, 2]
  | 5,2,5 => [5, 0, 6, 3, 2]
  | 5,2,6 => [5, 3, 6, 0, 1, 2]
  | 5,3,1 => [5, 3]
  | 5,3,2 => [5, 3]
  | 5,3,3 => [5, 0, 6, 3]
  | 5,3,4 => [5, 0, 1, 2, 3]
  | 5,3,5 => [5, 0, 1, 2, 3]
  | 5,4,2 => [5, 3, 4]
  | 5,4,3 => [5, 3, 4]
  | 5,4,4 => [5, 0, 6, 3, 4]
  | 5,4,5 => [5, 0, 1, 2, 3, 4]
  | 5,4,6 => [5, 0, 1, 2, 3, 4]
  | 5,5,1 => [5]
  | 5,6,2 => [5, 0, 6]
  | 5,6,3 => [5, 0, 6]
  | 5,6,5 => [5, 0, 1, 2, 3, 6]
  | 5,6,6 => [5, 0, 1, 2, 3, 6]
  | 6,0,1 => [6, 0]
  | 6,0,2 => [6, 0]
  | 6,0,3 => [6, 3, 5, 0]
  | 6,0,4 => [6, 3, 2, 1, 0]
  | 6,0,5 => [6, 3, 2, 1, 0]
  | 6,1,2 => [6, 0, 1]
  | 6,1,3 => [6, 0, 1]
  | 6,1,4 => [6, 3, 2, 1]
  | 6,1,5 => [6, 0, 5, 3, 2, 1]
  | 6,1,6 => [6, 0, 5, 3, 2, 1]
  | 6,2,2 => [6, 3, 2]
  | 6,2,3 => [6, 0, 1, 2]
  | 6,2,4 => [6, 0, 1, 2]
  | 6,2,5 => [6, 0, 5, 3, 2]
  | 6,2,6 => [6, 3, 5, 0, 1, 2]
  | 6,3,1 => [6, 3]
  | 6,3,2 => [6, 3]
  | 6,3,3 => [6, 0, 5, 3]
  | 6,3,4 => [6, 0, 1, 2, 3]
  | 6,3,5 => [6, 0, 1, 2, 3]
  | 6,4,2 => [6, 3, 4]
  | 6,4,3 => [6, 3, 4]
  | 6,4,4 => [6, 0, 5, 3, 4]
  | 6,4,5 => [6, 0, 1, 2, 3, 4]
  | 6,4,6 => [6, 0, 1, 2, 3, 4]
  | 6,5,2 => [6, 0, 5]
  | 6,5,3 => [6, 0, 5]
  | 6,5,5 => [6, 0, 1, 2, 3, 5]
  | 6,5,6 => [6, 0, 1, 2, 3, 5]
  | 6,6,1 => [6]
  | _,_,_ => []
theorem certificate (r s : Fin 7) (d : Fin 8) :
    conflict r s d.val=true →
      let R := walk r s d.val
      (0<d.val ∧ d.val≤R.length ∧ R.length≤d.val+1 ∧
       atIndex 0 R 0=r ∧ atIndex 0 R (R.length-1)=s ∧ Chain 0 R (adjacency edges)) := by
  fin_cases r <;> revert s d <;> decide +kernel

theorem restrict : ∀ (r s : Fin 7) (d : Fin 16), conflict r s d.val=true → 0<d.val ∧ d.val<8 := by
  decide +kernel

theorem flip : ∀ (r s : Fin 7) (d : Fin 16), conflict r s d.val=conflict s r d.val := by
  decide +kernel

def pick (i : Fin 5) : Fin 7 := atIndex 0 [1, 2, 4, 5, 6] i.val
def cap (p : Nat) := p+3

def getPlan (k : Nat) : List Nat :=
  match k with
  | 0 => [1, 99, 5, 99, 99, 99, 99, 2, 99, 99, 99, 99, 2, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 4, 99, 99, 99, 6, 4, 0, 1, 3, 6, 7, 99, 2, 3, 7, 99, 4, 99, 99]
  | 1 => [99, 2, 1, 99, 99, 2, 99, 1, 99, 99, 99, 99, 4, 99, 99, 99, 99, 3, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 1, 99, 99, 99, 3, 4, 0, 5, 6, 3, 4, 99, 5, 6]
  | 2 => [99, 99, 1, 99, 99, 99, 2, 1, 99, 99, 2, 99, 4, 99, 99, 99, 99, 4, 99, 99, 99, 99, 3, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 3, 99, 99, 99, 3, 4, 0, 5, 6]
  | 3 => [1, 99, 2, 99, 99, 99, 99, 2, 99, 99, 99, 99, 4, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 4, 99, 99, 99, 7, 2, 0, 1, 5, 3, 7, 99, 4, 5, 3, 99, 6, 99, 99, 99, 99, 5, 99, 99]
  | 4 => [99, 2, 1, 99, 99, 2, 99, 1, 99, 99, 99, 99, 3, 99, 99, 99, 99, 3, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 1, 99, 99, 99, 6, 5, 0, 3, 4, 6, 7, 99, 3, 4, 7, 99, 5, 99, 99]
  | 5 => [99, 99, 1, 99, 99, 99, 2, 1, 99, 99, 2, 99, 7, 99, 99, 99, 99, 4, 99, 99, 99, 99, 3, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 3, 99, 99, 99, 3, 4, 0, 5, 6, 3, 4, 99, 5, 6]
  | 6 => [4, 99, 99, 99, 99, 99, 99, 1, 99, 99, 99, 4, 1, 99, 99, 5, 99, 3, 99, 99, 99, 99, 3, 99, 99, 99, 99, 2, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 2, 99, 99, 99, 2, 3, 0, 5, 6]
  | 7 => [1, 99, 2, 99, 99, 99, 99, 2, 99, 99, 99, 99, 5, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 1, 99, 99, 99, 5, 2, 0, 4, 7, 3, 5, 99, 6, 7, 3, 99, 4, 99, 99, 99, 99, 6, 99, 99, 99, 4, 6, 99, 99]
  | 8 => [99, 2, 1, 99, 99, 2, 99, 1, 99, 99, 99, 99, 4, 99, 99, 99, 99, 4, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 1, 99, 99, 99, 7, 3, 0, 4, 5, 3, 7, 99, 4, 5, 3, 99, 6, 99, 99, 99, 99, 5, 99, 99]
  | 9 => [99, 99, 1, 99, 99, 99, 2, 1, 99, 99, 2, 99, 8, 99, 99, 99, 99, 3, 99, 99, 99, 99, 3, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 5, 99, 99, 99, 6, 5, 0, 3, 4, 6, 7, 99, 3, 4, 7, 99, 5, 99, 99]
  | 10 => [2, 99, 99, 99, 99, 99, 99, 1, 99, 99, 99, 3, 1, 99, 99, 3, 99, 2, 99, 99, 99, 99, 2, 99, 99, 99, 99, 4, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 4, 99, 99, 99, 4, 5, 0, 6, 7, 4, 5, 99, 6, 7]
  | 11 => [99, 99, 99, 99, 99, 4, 99, 99, 99, 99, 99, 99, 1, 99, 99, 99, 4, 1, 99, 99, 5, 99, 3, 99, 99, 99, 99, 3, 99, 99, 99, 99, 2, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 2, 99, 99, 99, 2, 3, 0, 5, 6]
  | 12 => [1, 99, 2, 99, 99, 99, 99, 2, 99, 99, 99, 99, 5, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 1, 99, 99, 99, 5, 2, 0, 3, 7, 4, 5, 99, 6, 7, 4, 99, 3, 99, 99, 99, 99, 6, 99, 99, 99, 3, 6, 99, 99, 99, 99, 4, 99, 99]
  | 13 => [99, 2, 1, 99, 99, 2, 99, 1, 99, 99, 99, 99, 6, 99, 99, 99, 99, 6, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 1, 99, 99, 99, 5, 3, 0, 4, 7, 3, 5, 99, 6, 7, 3, 99, 4, 99, 99, 99, 99, 5, 99, 99, 99, 4, 5, 99, 99]
  | 14 => [99, 99, 1, 99, 99, 99, 2, 1, 99, 99, 2, 99, 7, 99, 99, 99, 99, 5, 99, 99, 99, 99, 5, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 6, 99, 99, 99, 8, 3, 0, 4, 5, 3, 8, 99, 4, 5, 3, 99, 6, 99, 99, 99, 99, 4, 99, 99]
  | 15 => [2, 99, 99, 99, 99, 99, 99, 1, 99, 99, 99, 3, 1, 99, 99, 3, 99, 2, 99, 99, 99, 99, 2, 99, 99, 99, 99, 4, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 6, 99, 99, 99, 7, 6, 0, 4, 5, 7, 8, 99, 4, 5, 8, 99, 6, 99, 99]
  | 16 => [99, 99, 99, 99, 99, 2, 99, 99, 99, 99, 99, 99, 1, 99, 99, 99, 3, 1, 99, 99, 3, 99, 2, 99, 99, 99, 99, 2, 99, 99, 99, 99, 4, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 4, 99, 99, 99, 4, 5, 0, 6, 7, 4, 5, 99, 6, 7]
  | 17 => [99, 7, 99, 99, 99, 99, 99, 99, 99, 99, 4, 99, 99, 99, 99, 99, 99, 1, 99, 99, 99, 4, 1, 99, 99, 5, 99, 3, 99, 99, 99, 99, 3, 99, 99, 99, 99, 2, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 2, 99, 99, 99, 2, 3, 0, 5, 6]
  | 18 => [1, 2, 3, 4, 5, 99, 99, 3, 99, 99, 99, 99, 2, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 4, 3, 99, 2, 1, 6, 9, 0, 7, 8, 6, 9, 99, 7, 8, 9, 99, 10, 99, 99, 99, 99, 8, 99, 99, 99, 7, 6, 99, 99]
  | 19 => [99, 2, 1, 99, 99, 2, 3, 1, 4, 5, 99, 99, 11, 99, 99, 99, 99, 3, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 4, 6, 99, 5, 3, 6, 9, 0, 7, 8, 6, 9, 99, 7, 8, 9, 99, 10, 99, 99, 99, 99, 7, 99, 99]
  | 20 => [99, 99, 3, 99, 99, 99, 2, 1, 99, 99, 2, 3, 1, 4, 5, 99, 99, 11, 99, 99, 99, 99, 4, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 4, 6, 99, 5, 10, 6, 9, 0, 7, 8, 6, 9, 99, 7, 8, 9, 99, 10, 99, 99]
  | 21 => [7, 99, 99, 99, 99, 99, 99, 5, 99, 99, 99, 2, 1, 99, 99, 2, 5, 1, 7, 9, 99, 99, 8, 99, 99, 99, 99, 3, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 8, 6, 99, 9, 10, 6, 8, 0, 3, 4, 6, 10, 99, 3, 4]
  | 22 => [99, 99, 99, 99, 99, 8, 99, 99, 99, 99, 99, 99, 7, 99, 99, 99, 2, 1, 99, 99, 2, 7, 1, 8, 9, 99, 99, 4, 99, 99, 99, 99, 3, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 3, 6, 99, 4, 5, 3, 6, 0, 4, 5]
  | _ => []
def width (x : Fin 5) := if x=4 then 7 else 6
def path (x : Fin 5) := min (8+x.val) 11
def plan (x : Fin 5) (i : Nat) := getPlan ((([0,3,7,12,18] : List Nat)[x.val]?).getD 0+i)
def charge (R : List Nat) (a : Fin 5) {p : Nat} (j : Fin (p+1)) := (R[5*j.val+a.val]?).getD 99

def Valid (p i g : Nat) (R : List Nat) : Prop :=
  ∀ (a : Fin 5) (j : Fin (p+1)),
    conflict (pick a) 0 (gap j.val i)=false → conflict (pick a) 4 (gap j.val (i+g))=false →
    charge R a j<cap p ∧
    ∀ (b : Fin 5) (k : Fin (p+1)),charge R a j=charge R b k →
      (a=b ∧ j=k) ∨ conflict (pick a) (pick b) (gap j.val k.val)=true
instance (p i g : Nat) (R : List Nat) : Decidable (Valid p i g R) := by unfold Valid;infer_instance

def Ready (x : Fin 5) : Prop :=
  ∀ i : Fin (path x+1-width x),Valid (path x) i.val (width x) (plan x i.val)
instance (x : Fin 5) : Decidable (Ready x) := by unfold Ready;infer_instance

theorem ready (x : Fin 5) : Ready x := by
  fin_cases x <;> decide +kernel

theorem paid (p i g : Nat) (lo : 8≤p) (hi : p≤11)
    (shape : g=6 ∨ (p=11 ∧ g=7)) (fit : i+g≤p) : ∃ R,Valid p i g R := by
  have key : ∃ x : Fin 5,p=path x ∧ g=width x := by
    rcases shape with rfl|⟨rfl,rfl⟩
    · have options : p=8 ∨ p=9 ∨ p=10 ∨ p=11 := by omega
      rcases options with rfl|rfl|rfl|rfl
      · exact ⟨0,rfl,rfl⟩
      · exact ⟨1,rfl,rfl⟩
      · exact ⟨2,rfl,rfl⟩
      exact ⟨3,rfl,rfl⟩
    exact ⟨4,rfl,rfl⟩
  obtain ⟨x,rfl,rfl⟩ := key
  exact ⟨_,ready x ⟨i,by omega⟩⟩

theorem score {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (label : Fin 7 → V) (once : Function.Injective label)
    (apart : ∀ i j,P.vertex i≠label j)
    (physical : ∀ a b,adjacency edges a b → G.Adj (label a) (label b))
    (standard : ¬Extends P) (lo : 8≤p) (hi : p≤11)
    (i j : Fin (p+1)) (sep : i.val+6=j.val ∨ (p=11 ∧ i.val+7=j.val))
    (left : G.Adj (P.vertex i) (label 0)) (right : G.Adj (label 4) (P.vertex j)) :
    (∑ r : Fin 5,contacts P (label (pick r)))≤cap p := by
  classical
  have ordered (r s : Fin 7) (x y : Fin (p+1)) (order : x.val<y.val)
      (hitX : G.Adj (label r) (P.vertex x)) (hitY : G.Adj (label s) (P.vertex y))
      (edge : conflict r s (y.val-x.val)=true) : False := by
    have ready := restrict r s ⟨y.val-x.val,by have := y.isLt;omega⟩ edge
    let d := y.val-x.val
    obtain ⟨low,small,high,first,last,chain⟩ := certificate r s ⟨d,ready.2⟩ edge
    let R := walk r s d
    let n := R.length-1
    have size : R.length=n+1 := by
      change 0<d at low
      change d≤R.length at small
      dsimp [n]
      omega
    obtain ⟨T,tags⟩ := carrier G label once 0 R (adjacency edges) chain physical n size
    have clear (a : Fin (p+1)) (b : Fin (n+1)) : P.vertex a≠T.vertex b := by
      rw [tags]; exact apart a _
    have start : T.vertex ⟨0,by omega⟩=label r := by rw [tags]; exact congrArg _ first
    have finish : T.vertex ⟨n,by omega⟩=label s := by rw [tags]; exact congrArg _ last
    change d≤R.length at small
    change R.length≤d+1 at high
    exact standard (bridge_detour P T clear x y order
      (by dsimp [d] at small high;omega) (by dsimp [d] at small high;omega)
      (by rw [start];exact hitX.symm) (by rwa [finish]))
  have excluded (r s : Fin 7) (x y : Fin (p+1))
      (hitX : G.Adj (label r) (P.vertex x)) (hitY : G.Adj (label s) (P.vertex y)) :
      conflict r s (gap x.val y.val)=false := by
    by_contra! bad
    have edge : conflict r s (gap x.val y.val)=true := by simpa using bad
    have width : gap x.val y.val<16 := by unfold gap;have := x.isLt;have := y.isLt;omega
    have pos : 0<gap x.val y.val := (restrict _ _ ⟨_,width⟩ edge).1
    by_cases e : x.val<y.val
    · rw [show gap x.val y.val=y.val-x.val by unfold gap;omega] at edge
      exact ordered r s x y e hitX hitY edge
    have opposite : conflict s r (gap x.val y.val)=true := (flip r s ⟨_,width⟩).symm.trans edge
    rw [show gap x.val y.val=x.val-y.val by unfold gap;omega] at opposite
    unfold gap at pos
    exact ordered s r y x (by omega) hitY hitX opposite
  let g := j.val-i.val
  have meets : i.val+g=j.val := by unfold g; omega
  obtain ⟨R,verified⟩ := paid p i.val g lo hi (by omega) (by omega)
  let C := {a : Fin 5 × Fin (p+1) // G.Adj (label (pick a.1)) (P.vertex a.2)}
  have first (a : C) := excluded _ _ _ _ a.property left.symm
  have last (a : C) : conflict (pick a.val.1) 4 (gap a.val.2.val (i.val+g))=false := by
    rw [meets];exact excluded _ _ _ _ a.property right
  let encode (a : C) : Fin (cap p) := ⟨charge R a.val.1 a.val.2,(verified _ _ (first a) (last a)).1⟩
  have once : Function.Injective encode := by
    intro a b same
    have eq : charge R a.val.1 a.val.2=charge R b.val.1 b.val.2 := congrArg Fin.val same
    rcases (verified _ _ (first a) (last a)).2 _ _ eq with ⟨row,col⟩|failure
    · exact Subtype.ext (Prod.ext row col)
    exact Bool.noConfusion ((excluded _ _ _ _ a.property b.property).symm.trans failure)
  let index : C ≃ (Σ r : Fin 5,{k : Fin (p+1) // G.Adj (label (pick r)) (P.vertex k)}) :=
    ⟨fun a=>⟨a.val.1,⟨a.val.2,a.property⟩⟩,fun a=>⟨(a.1,a.2.val),a.2.property⟩,
     fun _=>rfl,fun _=>rfl⟩
  have cardRows := Fintype.card_congr index
  rw [Fintype.card_sigma] at cardRows
  change Fintype.card C=(∑ r : Fin 5,contacts P (label (pick r))) at cardRows
  have bound := Fintype.card_le_of_injective encode once
  rw [Fintype.card_fin,cardRows] at bound
  exact bound

#print axioms score
end Erdos556External.C14FourPair03
