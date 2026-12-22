module
import all TeamC30CyclicNumbers

namespace Erdos556External.TeamC30PathCells

open TeamC30CyclicNumbers
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 0

def cells68 : Array (Nat × Nat) := #[(10,11), (10,11), (11,11), (11,12), (11,13), (12,13), (13,13), (14,13), (14,14), (15,14), (16,14)]
def row68 : OrderPlan 68 23 16 :=
  cells_sound (cells := cells68) (by decide +kernel)

def cells69 : Array (Nat × Nat) := #[(10,13), (10,14), (11,14), (12,14), (13,14), (13,15), (14,15), (15,15)]
def row69 : OrderPlan 69 24 15 :=
  cells_sound (cells := cells69) (by decide +kernel)

def cells70 : Array (Nat × Nat) := #[(10,13), (10,13), (11,13), (11,14), (12,14), (13,14), (14,14), (15,14), (15,15)]
def row70 : OrderPlan 70 24 15 :=
  cells_sound (cells := cells70) (by decide +kernel)

def cells71 : Array (Nat × Nat) := #[(10,8), (10,8), (11,8), (10,10), (11,10), (12,10), (12,11), (13,11), (14,11), (15,11), (16,11), (17,11), (16,13), (17,13)]
def row71 : OrderPlan 71 23 17 :=
  cells_sound (cells := cells71) (by decide +kernel)

def cells72 : Array (Nat × Nat) := #[(10,11), (10,11), (11,11), (11,12), (11,13), (12,13), (13,13), (14,13), (14,14), (15,14), (16,14)]
def row72 : OrderPlan 72 24 16 :=
  cells_sound (cells := cells72) (by decide +kernel)

def cells73 : Array (Nat × Nat) := #[(10,9), (10,11), (10,11), (11,11), (12,11), (13,11), (12,13), (13,13), (14,13), (15,13), (16,13), (16,14)]
def row73 : OrderPlan 73 24 16 :=
  cells_sound (cells := cells73) (by decide +kernel)

def cells74 : Array (Nat × Nat) := #[(10,9), (10,9), (10,10), (11,10), (11,11), (12,11), (13,11), (14,11), (15,11), (14,13), (15,13), (16,13), (17,13)]
def row74 : OrderPlan 74 24 17 :=
  cells_sound (cells := cells74) (by decide +kernel)

def cells75 : Array (Nat × Nat) := #[(10,8), (10,8), (11,8), (10,10), (11,10), (12,10), (12,11), (13,11), (14,11), (15,11), (16,11), (17,11), (16,13), (17,13)]
def row75 : OrderPlan 75 24 17 :=
  cells_sound (cells := cells75) (by decide +kernel)

end Erdos556External.TeamC30PathCells
