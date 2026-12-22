module
import all OddCroppedWindowBudget
import all Odd32LongDetoursBlock
import all EvenCyclicDepartureCapacity

namespace Erdos556External.Odd31OrdinaryLongNumbers
open Odd32LongDetoursBlock
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

inductive Mode where
  | wide40 | wide42 | wide48 | paid25 | paid24 | paid23 | paid22

def links : Mode → Nat
  | .wide40 | .wide42 | .wide48 => 26
  | .paid25 => 25
  | .paid24 => 24
  | .paid23 => 23
  | .paid22 => 22

def stock : Mode → Nat
  | .wide40 => 40
  | .wide42 => 42
  | .wide48 => 48
  | .paid25 => 43
  | .paid24 => 44
  | .paid23 => 45
  | .paid22 => 46

def margin : Mode → Nat
  | .wide40 => 15
  | .wide42 => 14
  | .wide48 => 13
  | .paid25 => 16
  | .paid24 | .paid23 => 18
  | .paid22 => 21

def naturalHits (mode : Mode) (p : Nat) : Nat :=
  min (links mode-1) (min (p+1) (stock mode-(p+9)/4))

def hits (mode : Mode) (p : Nat) : Nat :=
  if 59≤p ∧ links mode=26 then max 24 (naturalHits mode p) else naturalHits mode p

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
    (p+6≤4*((stock mode-1)-(hits mode p-1)) ∨
      (hits mode p=24 ∧ 59≤p)) ∧
    EvenCyclicDepartureCapacity.blockCapacity p (width mode p)<hits mode p ∧
    ∀ q : Fin 62,7≤q.val → q.val+2≤width mode p →
      (Budget mode p q 4 ∨ Budget mode p q 5 ∨ Budget mode p q 6)

private instance (mode : Mode) (p : Nat) : Decidable (Ready mode p) := by
  unfold Ready
  infer_instance

private def Table (mode : Mode) : Prop := ∀ p : Fin 61,17≤ p.val → Ready mode p
private instance (mode : Mode) : Decidable (Table mode) := by
  unfold Table
  infer_instance

private theorem wide40_checked : Table .wide40 := by decide +kernel
private theorem wide42_checked : Table .wide42 := by decide +kernel
private theorem wide48_checked : Table .wide48 := by decide +kernel
private theorem paid25_checked : Table .paid25 := by decide +kernel
private theorem paid24_checked : Table .paid24 := by decide +kernel
private theorem paid23_checked : Table .paid23 := by decide +kernel
private theorem paid22_checked : Table .paid22 := by decide +kernel

theorem ready (mode : Mode) {p : Nat} (lo : 17≤p) (hi : p≤60) : Ready mode p := by
  have table : Table mode := by
    cases mode
    · exact wide40_checked
    · exact wide42_checked
    · exact wide48_checked
    · exact paid25_checked
    · exact paid24_checked
    · exact paid23_checked
    exact paid22_checked
  exact table ⟨p,by omega⟩ lo

#print axioms ready
end Erdos556External.Odd31OrdinaryLongNumbers
