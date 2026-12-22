module
import all C16SparseTally
namespace Erdos556External.C14FourRates
set_option autoImplicit false
set_option maxHeartbeats 14000000

def permit (a b c d e f g h : Bool) (i j : Fin 5) : Bool :=
  match i.val,j.val with
  | 0,1 | 1,0 | 1,2 | 2,2 | 3,2 | 3,4 | 4,3 => true
  | 0,3 | 3,0 => a
  | 1,4 | 4,1 => b
  | 0,4 | 4,0 => c
  | 1,3 | 3,1 => d
  | 0,2 => e
  | 4,2 => f
  | 2,0 => g
  | 2,4 => h
  | _,_ => false

def keep (a b e f : Bool) (t : Fin 5 × Fin 5) : Bool :=
  match t.1.val,t.2.val with
  | 0,3 => !b
  | 0,4 => true
  | 1,3 => !(e || f)
  | 1,4 => !a
  | _,_ => false

def room (c d g h : Bool) : Nat :=
  if g && h then 18 else if c then 17 else if d || g || h then 15 else 13

def rebate (g h : Bool) : Nat := if g || h then 0 else 1

theorem rates : ∀ a b c d e f g h : Bool,(d=true → g=false ∧ h=false) →
    Fintype.card {u : Fin 5×Fin 5 // permit a b c d e f g h u.1 u.2=true}+
      Fintype.card {u : Fin 5×Fin 5 // u.1<u.2 ∧ keep a b e f u=true} ≤
        room c d g h+rebate g h := by
  decide +kernel

#print axioms rates
end Erdos556External.C14FourRates
