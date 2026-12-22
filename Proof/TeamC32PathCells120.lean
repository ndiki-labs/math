module
import all TeamC32CyclicNumbers

namespace Erdos556External.TeamC32PathCells

open TeamC32CyclicNumbers
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 0

def cells120 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row120 : OrderPlan 120 31 19 :=
  cells_sound (cells := cells120) (by decide +kernel)

def cells121 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row121 : OrderPlan 121 32 18 :=
  cells_sound (cells := cells121) (by decide +kernel)

def cells122 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row122 : OrderPlan 122 32 18 :=
  cells_sound (cells := cells122) (by decide +kernel)

def cells123 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row123 : OrderPlan 123 32 18 :=
  cells_sound (cells := cells123) (by decide +kernel)

def cells124 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row124 : OrderPlan 124 32 19 :=
  cells_sound (cells := cells124) (by decide +kernel)

def cells125 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row125 : OrderPlan 125 33 18 :=
  cells_sound (cells := cells125) (by decide +kernel)

end Erdos556External.TeamC32PathCells
