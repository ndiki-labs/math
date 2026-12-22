module
import all OddCroppedWindowBudget
import all Odd32LongDetoursBlock
import all EvenCyclicDepartureCapacity

namespace Erdos556External.Odd30OrdinaryLongNumbers
open Odd32LongDetoursBlock
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

inductive Mode where
  | narrow21 | low22 | strong23 | plain23 | paid25 | wide14 | wide13

def links : Mode → Nat
  | .narrow21 => 21
  | .low22 => 22
  | .strong23 | .plain23 => 23
  | .paid25 => 25
  | .wide14 | .wide13 => 26

def stock : Mode → Nat
  | .narrow21 | .wide13 => 48
  | .low22 => 37
  | .strong23 => 38
  | .plain23 => 39
  | .paid25 => 40
  | .wide14 => 47

def margin : Mode → Nat
  | .narrow21 => 34
  | .low22 => 19
  | .strong23 => 18
  | .plain23 => 17
  | .paid25 => 16
  | .wide14 => 14
  | .wide13 => 13

def hits (mode : Mode) (p : Nat) : Nat :=
  min (links mode-1) (min (p+1) (stock mode-(p+9)/4))

def width (mode : Mode) (p : Nat) : Nat :=
  ((List.range (p+1)).find? fun w=>decide (8≤w ∧
    EvenCyclicDepartureCapacity.blockCapacity p w < hits mode p)).getD 8

def limit (p q : Nat) : Nat := (p+4*((q+1)/4))/((q+1)/4)

def Budget (mode : Mode) (p q a : Nat) : Prop :=
  3*(a-1)+3*q+limit p q<margin mode-3+p+8 ∧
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

private def Table (mode : Mode) : Prop := ∀ p : Fin 59,17≤ p.val → Ready mode p
private instance (mode : Mode) : Decidable (Table mode) := by
  unfold Table
  infer_instance

theorem ready (mode : Mode) {p : Nat} (lo : 17≤p) (hi : p≤58) : Ready mode p := by
  have table : Table mode := by cases mode <;> decide +kernel
  exact table ⟨p,by omega⟩ lo

#print axioms ready
end Erdos556External.Odd30OrdinaryLongNumbers
