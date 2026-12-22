module
import all TeamC32CyclicNumbers

namespace Erdos556External.TeamC32PathCells

open TeamC32CyclicNumbers
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 0

def cells64 : Array (Nat × Nat) := #[(10,14), (10,14), (11,14), (12,14), (12,15), (13,15), (14,15), (15,15), (15,16), (15,17)]
def row64 : OrderPlan 64 23 15 :=
  cells_sound (cells := cells64) (by decide +kernel)

def cells65 : Array (Nat × Nat) := #[(10,15), (10,15), (11,15), (11,16), (11,17), (12,17), (13,17), (14,17), (14,18)]
def row65 : OrderPlan 65 24 14 :=
  cells_sound (cells := cells65) (by decide +kernel)

def cells66 : Array (Nat × Nat) := #[(10,15), (10,15), (11,15), (12,15), (12,16), (13,16), (13,17), (14,17), (15,17)]
def row66 : OrderPlan 66 24 15 :=
  cells_sound (cells := cells66) (by decide +kernel)

def cells67 : Array (Nat × Nat) := #[(10,14), (10,15), (11,15), (12,15), (13,15), (14,15), (14,16), (14,17), (15,17)]
def row67 : OrderPlan 67 24 15 :=
  cells_sound (cells := cells67) (by decide +kernel)

def cells68 : Array (Nat × Nat) := #[(10,14), (11,14), (12,14), (12,15), (13,15), (14,15), (15,15), (15,16), (15,17)]
def row68 : OrderPlan 68 24 15 :=
  cells_sound (cells := cells68) (by decide +kernel)

def cells69 : Array (Nat × Nat) := #[(10,13), (10,14), (11,14), (12,14), (13,14), (13,15), (14,15), (15,15), (16,15), (16,16)]
def row69 : OrderPlan 69 24 16 :=
  cells_sound (cells := cells69) (by decide +kernel)

def cells70 : Array (Nat × Nat) := #[(10,15), (11,15), (12,15), (12,16), (13,16), (13,17), (14,17), (15,17)]
def row70 : OrderPlan 70 25 15 :=
  cells_sound (cells := cells70) (by decide +kernel)

def cells71 : Array (Nat × Nat) := #[(10,15), (11,15), (12,15), (13,15), (14,15), (14,16), (14,17), (15,17)]
def row71 : OrderPlan 71 25 15 :=
  cells_sound (cells := cells71) (by decide +kernel)

end Erdos556External.TeamC32PathCells
