module
import all TeamC32CyclicNumbers

namespace Erdos556External.TeamC32PathCells

open TeamC32CyclicNumbers
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 0

def cells80 : Array (Nat × Nat) := #[(10,11), (10,11), (11,11), (11,12), (11,13), (12,13), (13,13), (14,13), (14,14), (15,14), (16,14), (17,14), (17,15)]
def row80 : OrderPlan 80 26 17 :=
  cells_sound (cells := cells80) (by decide +kernel)

def cells81 : Array (Nat × Nat) := #[(10,9), (10,11), (10,11), (11,11), (12,11), (13,11), (12,13), (13,13), (14,13), (15,13), (16,13), (16,14), (17,14), (18,14)]
def row81 : OrderPlan 81 26 18 :=
  cells_sound (cells := cells81) (by decide +kernel)

def cells82 : Array (Nat × Nat) := #[(10,9), (10,9), (10,10), (11,10), (11,11), (12,11), (13,11), (14,11), (15,11), (14,13), (15,13), (16,13), (17,13), (17,14), (18,14)]
def row82 : OrderPlan 82 26 18 :=
  cells_sound (cells := cells82) (by decide +kernel)

def cells83 : Array (Nat × Nat) := #[(10,8), (10,8), (11,8), (10,10), (11,10), (12,10), (12,11), (13,11), (14,11), (15,11), (16,11), (17,11), (16,13), (17,13), (18,13), (18,14)]
def row83 : OrderPlan 83 26 18 :=
  cells_sound (cells := cells83) (by decide +kernel)

def cells84 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (11,8), (10,10), (11,10), (12,10), (13,10), (14,10), (14,11), (15,11), (16,11), (17,11), (18,11), (18,11), (18,13), (18,13)]
def row84 : OrderPlan 84 26 18 :=
  cells_sound (cells := cells84) (by decide +kernel)

def cells85 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (11,8), (11,9), (12,9), (12,10), (13,10), (14,10), (15,10), (16,10), (16,11), (17,11), (18,11), (18,11), (18,11), (18,13)]
def row85 : OrderPlan 85 26 18 :=
  cells_sound (cells := cells85) (by decide +kernel)

def cells86 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (11,9), (12,9), (13,9), (13,10), (14,10), (15,10), (16,10), (17,10), (18,10), (18,11), (18,11), (18,11), (18,11)]
def row86 : OrderPlan 86 26 18 :=
  cells_sound (cells := cells86) (by decide +kernel)

def cells87 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (11,9), (12,9), (13,9), (14,9), (15,9), (15,10), (16,10), (17,10), (18,10), (18,10), (18,10), (18,11), (18,11)]
def row87 : OrderPlan 87 26 18 :=
  cells_sound (cells := cells87) (by decide +kernel)

end Erdos556External.TeamC32PathCells
