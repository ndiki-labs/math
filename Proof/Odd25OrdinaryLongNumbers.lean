module
import all OddReducedWindowBudget
import all OddCroppedWindowBudget
import all Odd26LongDetoursBlock
import all EvenCyclicDepartureCapacity

namespace Erdos556External.Odd25OrdinaryLongNumbers
open Odd26LongDetoursBlock
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

inductive Mode where
  | case0
  | case1
  | case2
  | case3
  | case4
  | case5
  | case6
  | case7
  | case8
  | case9
  | case10
  | case11
  | case12

def links : Mode → Nat
  | .case0 => 20
  | .case1 => 20
  | .case2 => 20
  | .case3 => 21
  | .case4 => 21
  | .case5 => 21
  | .case6 => 21
  | .case7 => 22
  | .case8 => 22
  | .case9 => 23
  | .case10 => 24
  | .case11 => 26
  | .case12 => 26

def stock : Mode → Nat
  | .case0 => 36
  | .case1 => 37
  | .case2 => 38
  | .case3 => 33
  | .case4 => 36
  | .case5 => 37
  | .case6 => 38
  | .case7 => 33
  | .case8 => 39
  | .case9 => 39
  | .case10 => 40
  | .case11 => 41
  | .case12 => 42

def margin : Mode → Nat
  | .case0 => 19
  | .case1 => 17
  | .case2 => 15
  | .case3 => 24
  | .case4 => 16
  | .case5 => 15
  | .case6 => 14
  | .case7 => 14
  | .case8 => 13
  | .case9 => 12
  | .case10 => 11
  | .case11 => 10
  | .case12 => 9

def hits (mode : Mode) (p : Nat) : Nat :=
  min (links mode-1) (min (p+1) (stock mode-(p+9)/4))

def width (mode : Mode) (p : Nat) : Nat :=
  ((List.range (p+1)).find? fun w=>decide (8≤w ∧
    EvenCyclicDepartureCapacity.blockCapacity p w < hits mode p)).getD 8

def limit (p q : Nat) : Nat :=
  if q=10 then min (OddReducedWindowBudget.limit p q) ((4*p+40)/9)
  else OddReducedWindowBudget.limit p q

def Budget (mode : Mode) (p q a : Nat) : Prop :=
  2*(a-1)+3*q+limit p q<margin mode-3+p+8 ∧
    contactCap p a+a*((q+2)/2)<margin mode-3+(a-4)*(stock mode-1)+p+q+2+a

private instance (mode : Mode) (p q a : Nat) : Decidable (Budget mode p q a) := by
  unfold Budget
  infer_instance

def Ready (mode : Mode) (p : Nat) : Prop :=
  7≤hits mode p ∧ hits mode p≤links mode-1 ∧ hits mode p≤p+1 ∧
    8≤width mode p ∧ width mode p≤p ∧
    p+6≤4*((stock mode-1)-(hits mode p-1)) ∧
    EvenCyclicDepartureCapacity.blockCapacity p (width mode p)<hits mode p ∧
    ∀ q : Fin 62,7≤q.val → q.val+2≤width mode p →
      (Budget mode p q 4 ∨ Budget mode p q 5 ∨ Budget mode p q 6)

private instance (mode : Mode) (p : Nat) : Decidable (Ready mode p) := by
  unfold Ready
  infer_instance

private def Table (mode : Mode) : Prop := ∀ p : Fin 49,17≤ p.val → Ready mode p
private instance (mode : Mode) : Decidable (Table mode) := by
  unfold Table
  infer_instance

theorem ready (mode : Mode) {p : Nat} (lo : 17≤p) (hi : p≤48) : Ready mode p := by
  have table : Table mode := by cases mode <;> decide +kernel
  exact table ⟨p,by omega⟩ lo

#print axioms ready
end Erdos556External.Odd25OrdinaryLongNumbers
