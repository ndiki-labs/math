module
import all TeamC32CyclicNumbers

namespace Erdos556External.TeamC32PathCells

open TeamC32CyclicNumbers
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 0

def cells72 : Array (Nat × Nat) := #[(10,14), (11,14), (12,14), (12,15), (13,15), (14,15), (15,15), (15,16), (15,17)]
def row72 : OrderPlan 72 25 15 :=
  cells_sound (cells := cells72) (by decide +kernel)

def cells73 : Array (Nat × Nat) := #[(10,13), (10,14), (11,14), (12,14), (13,14), (13,15), (14,15), (15,15), (16,15), (16,16)]
def row73 : OrderPlan 73 25 16 :=
  cells_sound (cells := cells73) (by decide +kernel)

def cells74 : Array (Nat × Nat) := #[(10,13), (10,13), (11,13), (11,14), (12,14), (13,14), (14,14), (15,14), (15,15), (16,15), (17,15)]
def row74 : OrderPlan 74 25 17 :=
  cells_sound (cells := cells74) (by decide +kernel)

def cells75 : Array (Nat × Nat) := #[(10,11), (10,13), (10,13), (11,13), (12,13), (13,13), (13,14), (14,14), (15,14), (16,14), (16,15), (17,15)]
def row75 : OrderPlan 75 25 17 :=
  cells_sound (cells := cells75) (by decide +kernel)

def cells76 : Array (Nat × Nat) := #[(10,11), (10,11), (11,11), (11,12), (11,13), (12,13), (13,13), (14,13), (14,14), (15,14), (16,14), (17,14), (17,15)]
def row76 : OrderPlan 76 25 17 :=
  cells_sound (cells := cells76) (by decide +kernel)

def cells77 : Array (Nat × Nat) := #[(10,13), (10,14), (11,14), (12,14), (13,14), (13,15), (14,15), (15,15), (16,15), (16,16)]
def row77 : OrderPlan 77 26 16 :=
  cells_sound (cells := cells77) (by decide +kernel)

def cells78 : Array (Nat × Nat) := #[(10,13), (10,13), (11,13), (11,14), (12,14), (13,14), (14,14), (15,14), (15,15), (16,15), (17,15)]
def row78 : OrderPlan 78 26 17 :=
  cells_sound (cells := cells78) (by decide +kernel)

def cells79 : Array (Nat × Nat) := #[(10,11), (10,13), (10,13), (11,13), (12,13), (13,13), (13,14), (14,14), (15,14), (16,14), (16,15), (17,15)]
def row79 : OrderPlan 79 26 17 :=
  cells_sound (cells := cells79) (by decide +kernel)

end Erdos556External.TeamC32PathCells
